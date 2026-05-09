# DBSP Partition Propagation — план формализации в Lean4

Date: 2026-05-09
Status: draft
Related:
  - ../../grasp-dbsp/docs/partition-propagation.md
  - ../../grasp/docs/partition-semantics.md
  - ../Semantics/DbspCore/Circuits.lean

---

## 1. Цель

Формализовать теорию **partition propagation** для DBSP-цепей в Lean4:
статический анализ графа операторов, вычисляющий границы предикатов
на выходных потоках по предикатам на входных (прямой ход) и наоборот
(обратный ход). Без доступа к данным, состоянию или времени.

Формализация параметризуется над **произвольной** `BooleanAlgebra` с
цилиндрификацией, не привязана к NNF-представлению.

---

## 2. Что уже есть в проекте

| Компонент | Расположение | Содержание |
|---|---|---|
| Generic DBSP operators | `Semantics/DbspCore/` | Потоки, каузальность/строгость, интеграл/дериватив, инкрементализация |
| Circuit AST | `Semantics/DbspCore/Circuits.lean` | `ckt` с `delay`, `derivative`, `integral`, `lifting`, `seq`, `par`, `feedback`, `denote` |
| Z-sets | `Semantics/DbspRelational/ZSet.lean` | `Finsupp A ℤ` |
| Relational algebra | `Semantics/DbspRelational/Relational.lean` | `distinct`, `filter`, `union`, `product`, `equi-join`, `intersect`, `difference` |
| Incremental relational | `Semantics/DbspRelational/RelationalIncremental.lean` | Инкрементальные версии relational-операторов |
| Aggregation | `Semantics/DbspRelational/Aggregation.lean` | `count`, `sum` |
| Recursion | `Semantics/DbspRelational/Recursive.lean` | Naive/seminaive fixpoint |

---

## 3. Что даёт mathlib4

| Структура | Модуль mathlib4 | Применение |
|---|---|---|
| `BooleanAlgebra` | `Mathlib/Order/BooleanAlgebra/Defs.lean` | Алгебра предикатов: `⊓`/`⊔`/`ᶜ`/`⊤`/`⊥` |
| `GaloisConnection` | `Mathlib/Order/GaloisConnection/Defs.lean` | Центральное: `post P ≤ P_out ↔ P ≤ p̃re P_out` |
| `GaloisInsertion` | Там же | Когда post сюръективен |
| `OrderHom.lfp`/`.gfp` | `Mathlib/Order/FixedPoints.lean` | Fixpoint рекурсивных SCC |
| `lfp_eq_sSup_iterate` | Там же | Итеративная формула lfp |
| `Monotone`/`Antitone` | `Mathlib/Order/Basic.lean` | Монотонность post/p̃re |
| `Fintype` | `Mathlib/Data/Fintype/Basic.lean` | Конечная решётка → сходимость fixpoint |
| `Function.iterate` `^[n]` | `Mathlib/Logic/Function/Iterate.lean` | Итерации fixpoint |

Всё готово. Не нужно изобретать.

---

## 4. Что строим с нуля

| Компонент | Назначение |
|---|---|
| `CylindricPred` typeclass | Абстрактная цилиндрическая алгебра предикатов: `cyl`, `lift`, `diag` |
| `SetPred` модель | Конкретная реализация через `Set`, проверка непротиворечивости аксиом |
| `Schema`/`Column` | Привязка имён колонок к позициям в tuple-типе |
| `FunctionImage` typeclass | `f_img`/`f_pre` для propagation через `map` |
| `FinitePredBasis` | Конечная подалгебра → гарантия сходимости fixpoint |
| `post`/`p̃re` для операторов | Формулы для filter, map, plus, neg, join, aggregate, distinct, delay, integrate |
| Теоремы Галуа | `GaloisConnection` для каждого оператора |
| Дистрибутивность | `post (P ⊔ Q) = post P ⊔ post Q` для всех операторов |
| Soundness | Связь propagation с `ZSet`-семантикой |

---

## 5. Модули (новый подпроект)

```
semantics/Semantics/DbspPartition/
├── Schema.lean             ( 60 строк)
├── PredicateAlgebra.lean   (120 строк)
├── SetModel.lean           (100 строк)
├── FunctionImage.lean      (100 строк)
├── Propagation.lean        (200 строк)
├── Galois.lean             (180 строк)
├── FiniteBasis.lean        (100 строк)
├── OperatorRules.lean      ( 80 строк)
└── Soundness.lean          (100 строк)

Итого: ~1040 строк
```

Агрегатор: `Semantics/DbspPartition.lean` (импортирует все модули).

---

## 6. `CylindricPred` typeclass

```lean
class CylindricPred (Pred : Type → Type) [∀ σ, BooleanAlgebra (Pred σ)] where
  /-- Existentially quantify column at position `σ` of tuple `σ × τ` -/
  cyl   {σ τ : Type} : Pred (σ × τ) → Pred σ
  /-- Extend predicate with unconstrained column (⊤ on new column) -/
  lift  {σ τ : Type} : Pred σ → Pred (σ × τ)
  /-- Diagonal: equality of two columns of same type -/
  diag  {σ τ : Type} : Pred (σ × τ × τ)

  -- Axioms
  cyl_bot                : cyl (⊥ : Pred (σ × τ)) = (⊥ : Pred σ)
  cyl_sup P Q            : cyl (P ⊔ Q) = cyl P ⊔ cyl Q
  lift_bot               : lift (⊥ : Pred σ) = (⊥ : Pred (σ × τ))
  lift_top               : lift (⊤ : Pred σ) = (⊤ : Pred (σ × τ))
  lift_inf P Q           : lift (P ⊓ Q) = lift P ⊓ lift Q
  lift_sup P Q           : lift (P ⊔ Q) = lift P ⊔ lift Q
  lift_compl P           : lift Pᶜ = (lift P)ᶜ
  lift_cyl_cancel P      : cyl (lift P) = P
  diag_refl              : cyl (cyl diag) = (⊤ : Pred σ)

/-- Universal quantification (inner cylindrification) -/
def CylindricPred.univ_cyl [CylindricPred Pred] {σ τ : Type} (P : Pred (σ × τ)) : Pred σ :=
  (cyl Pᶜ)ᶜ

/-- Rename column: swap positions via temporary diagonal + cyl -/
def CylindricPred.rename [CylindricPred Pred] {σ τ : Type} (P : Pred (σ × τ)) : Pred (τ × σ) := ...
```

**Мотивация аксиом:**

| Аксиома | Где используется в propagation |
|---|---|
| `cyl_bot` | `post ⊥ = ⊥` (строгость) |
| `cyl_sup` | `post (P ∨ Q) = post P ∨ post Q` (дистрибутивность) |
| `lift_*` (гомоморфизм) | Расширение предиката на join-схему |
| `lift_cyl_cancel` | Цилиндрификация только что добавленной колонки убирает её |
| `diag_refl` | После цилиндрификации диагонали остаётся ⊤ |

---

## 7. `FinitePredBasis` — конечная подалгебра

```lean
structure FinitePredBasis (Pred : Type → Type) [∀ σ, BooleanAlgebra (Pred σ)]
    [CylindricPred Pred] (σ : Type) where
  atoms : Finset (Pred σ)
  generates : ∀ (P : Pred σ), P ∈ Subalgebra.closure (atoms : Set (Pred σ))
  fintype_closure : Fintype (Subalgebra.closure (atoms : Set (Pred σ)))

theorem fixpoint_converges [FinitePredBasis Pred σ]
    (f : Pred σ → Pred σ) (hmono : Monotone f) :
    ∃ n : ℕ, f^[n] ⊥ = OrderHom.lfp ⟨f, hmono⟩ := ...
```

**Идея доказательства:** цепь `⊥ ≤ f ⊥ ≤ f² ⊥ ≤ ...` монотонна. На конечной решётке (Fintype) она стабилизируется — значит достигает lfp. Использует `wf_lt_of_finite` или явную индукцию по размеру.

---

## 8. `post`/`p̃re` для операторов

### 8.1 Простые операторы (stateless, линейные)

```lean
def post_filter (φ : Pred σ) (P : Pred σ) : Pred σ := P ⊓ φ
def pre_filter  (φ : Pred σ) (P : Pred σ) : Pred σ := φᶜ ⊔ P

def post_plus (P_a P_b : Pred σ) : Pred σ := P_a ⊔ P_b
def pre_plus  (P : Pred σ) : Pred σ := P

def post_neg (P : Pred σ) : Pred σ := P
def pre_neg  (P : Pred σ) : Pred σ := P

def post_delay (P : Pred σ) : Pred σ := P
def pre_delay  (P : Pred σ) : Pred σ := P

def post_integrate (P : Pred σ) : Pred σ := P
def pre_integrate  (P : Pred σ) : Pred σ := P

def post_distinct (P : Pred σ) : Pred σ := P
def pre_distinct  (P : Pred σ) : Pred σ := P
```

### 8.2 `map` (через `FunctionImage`)

```lean
class FunctionImage (Pred : Type → Type) [∀ σ, BooleanAlgebra (Pred σ)] [CylindricPred Pred]
    (τ_in τ_out : Type) (f : τ_in → τ_out) where
  img {σ : Type} : Pred (σ × τ_in) → Pred (σ × τ_out)
  pre {σ : Type} : Pred (σ × τ_out) → Pred (σ × τ_in)
  galois {σ} : GaloisConnection img pre

def post_map [FunctionImage Pred τ_in τ_out f] (P : Pred (σ × τ_in)) : Pred (σ × τ_out) :=
  FunctionImage.img f P

def pre_map [FunctionImage Pred τ_in τ_out f] (P : Pred (σ × τ_out)) : Pred (σ × τ_in) :=
  FunctionImage.pre f P
```

### 8.3 `join`

```lean
/-- Join двух IndexedZSet по общему ключу κ -/
def post_join [CylindricPred Pred]
    (P_left  : Pred (κ × α))    -- key × value_left
    (P_right : Pred (κ × β))    -- key × value_right
    : Pred (κ × α × β) :=       -- key × value_left × value_right
  let P_l : Pred (κ × α × β) :=
    -- lift P_left на третью колонку (β с ⊤)
    -- lift P_right на вторую колонку (α с ⊤)
    -- (нужен перестановочный lift₂, lift₃ или композиция lift + rename)
    ...
  P_l ⊓ P_r ⊓ (diag : Pred (κ × α × β))   -- + equality на ключах
```

Точная формула: `P_left` и `P_right` расширяются (lift) на общую схему `κ × α × β`, пересекаются, затем накладывается диагональ на ключи `κ`. Поскольку в tuple-модели join уже по позиции 1 общего ключа — диагональ может быть избыточна (ключ и так общий).

### 8.4 `aggregate`

```lean
def post_aggregate [CylindricPred Pred] (group_cols : σ) (agg_cols : τ)
    (P : Pred (σ × τ)) : Pred (σ × Unit) :=
  -- цилиндрификация по aggregate-колонкам
  -- на месте агрегата — ⊤
  lift (cyl P)   -- cyl убирает τ, lift добавляет Unit с ⊤

def pre_aggregate [CylindricPred Pred] (group_cols : σ) (P_out : Pred (σ × Unit))
    (P : Pred (σ × τ)) : Pred (σ × τ) :=
  -- ограничение на group_cols переносится, на agg_cols — ⊤
  lift (cyl P_out) ⊓ (⊤ : Pred τ)
```

---

## 9. Ключевые теоремы

### 9.1 Связка Галуа (для каждого оператора)

```lean
theorem post_pre_galois_filter (φ : Pred σ) :
    GaloisConnection (post_filter φ) (pre_filter φ) := by
  intro P P_out
  simp [post_filter, pre_filter]
  -- P ⊓ φ ≤ P_out ↔ P ≤ φᶜ ⊔ P_out
  -- Стандартное BooleanAlgebra тождество
  exact inf_le_iff.mp ?_

theorem post_pre_galois_map [FunctionImage Pred τ₁ τ₂ f] :
    GaloisConnection (post_map f) (pre_map f) :=
  FunctionImage.galois f

theorem post_pre_galois_plus :
    GaloisConnection (λ (P_a, P_b) => post_plus P_a P_b) (λ P => (pre_plus P, pre_plus P)) := ...

theorem post_pre_galois_join [CylindricPred Pred] (P_right : Pred (κ × β)) :
    GaloisConnection (λ P_left => post_join P_left P_right) (pre_join P_right) := ...
```

### 9.2 Дистрибутивность post по ∨

```lean
theorem post_sup_filter (φ P Q : Pred σ) :
    post_filter φ (P ⊔ Q) = post_filter φ P ⊔ post_filter φ Q := by
  simp [post_filter]; exact inf_sup_left

theorem post_sup_plus (P_a P_b Q_a Q_b : Pred σ) :
    post_plus (P_a ⊔ Q_a) (P_b ⊔ Q_b) =
    post_plus P_a P_b ⊔ post_plus Q_a Q_b := by
  simp [post_plus]; abel

theorem post_sup_join [CylindricPred Pred]
    (P_left₁ P_left₂ : Pred (κ × α)) (P_right : Pred (κ × β)) :
    post_join (P_left₁ ⊔ P_left₂) P_right =
    post_join P_left₁ P_right ⊔ post_join P_left₂ P_right := by
  -- следует из cyl_sup + lift_sup + дистрибутивности ⊓ над ⊔
  simp [post_join, inf_sup_right, cyl_sup, lift_sup]
```

### 9.3 Сходимость fixpoint

```lean
theorem fixpoint_converges [FinitePredBasis Pred σ]
    (f : Pred σ → Pred σ) (hmono : Monotone f) :
    ∃ n : ℕ, f^[n] ⊥ = OrderHom.lfp ⟨f, hmono⟩ := by
  have hfinite : Finite {x | f x = x} := ...
  have hchain : Monotone (λ n => f^[n] ⊥) := ...
  -- на конечной решётке монотонная цепь стабилизируется
  obtain ⟨n, h⟩ := Fintype.exists_monotone_stabilizes hchain
  ...
```

### 9.4 Soundness

```lean
-- Для ZSet-операторов: если все входные элементы ∈ P_in,
-- то все выходные ∈ post P_in
theorem soundness_filter [CylindricPred Pred]
    (φ : ZSet α → Prop) [DecidablePred φ]
    (z : ZSet α) (P : Pred α) :
    (∀ a ∈ z.support, a ⊨ P) → (∀ b ∈ (ZSet.filter φ z).support, b ⊨ post_filter φ P) := ...
```

---

## 10. План итераций

| # | Файл | Содержание | Строк | Зависит от |
|---|---|---|---|---|
| 1 | `Schema.lean` | `Column`, `Schema`, `Tuple`, проекция по имени в позицию | 60 | — |
| 2 | `PredicateAlgebra.lean` | `CylindricPred` typeclass: 6 операций + 9 аксиом | 120 | mathlib `BooleanAlgebra` |
| 3 | `SetModel.lean` | `SetPred σ := Set σ`, доказательство всех аксиом `CylindricPred` | 100 | 2 |
| 4 | `FunctionImage.lean` | `FunctionImage` typeclass, `LinearFunction`, `MonotoneFunction` | 100 | 2 |
| 5 | `Propagation.lean` | `post`/`p̃re` для filter, plus, neg, map, join, aggregate, distinct, delay, integrate | 200 | 2, 3, 4 |
| 6 | `Galois.lean` | `GaloisConnection` теоремы, дистрибутивность, монотонность для каждого оператора | 180 | 5 |
| 7 | `FiniteBasis.lean` | `FinitePredBasis`, fixpoint convergence | 100 | 2 |
| 8 | `OperatorRules.lean` | Инстансы для `ZSet`-операторов из `DbspRelational` | 80 | 5, 6 |
| 9 | `Soundness.lean` | Soundness: propagation соответствует `ZSet`-семантике | 100 | 8 |
| 10 | `DbspPartition.lean` | Агрегатор: `import` всех модулей | 10 | 1–9 |

**Итого: ~1050 строк + доказательства.**

---

## 11. Импорты (новые mathlib-зависимости)

```lean
import Mathlib.Order.BooleanAlgebra
import Mathlib.Order.GaloisConnection
import Mathlib.Order.FixedPoints
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Iterate
```

Плюс существующие: `Semantics.DbspCore`, `Semantics.DbspRelational`.

---

## 12. Открытые вопросы

1. **Точная формула lift через n-арные произведения.** `lift` для добавления колонки в середину или в конец tuple-типа. Нужны вспомогательные `lift₂ {σ τ υ} : Pred (σ × τ) → Pred (σ × τ × υ)` и т.д. Или выражать через композицию `lift` + `rename`.

2. **Диагональ в join.** В tuple-модели join по общему ключу: обе стороны имеют колонку одного типа на одной позиции. Диагональ тривиальна (одна и та же позиция) или нужна для ключей на разных позициях? Зависит от того, как в `DbspRelational` моделируется join.

3. **Связь с `ckt` AST.** Доказывать ли soundness propagation для `ckt.lifting f` или достаточно для конкретных `ZSet`-операторов? Предлагаю начать с `ZSet`-операторов; `ckt`-связь — опциональное расширение.

4. **`Decidable` vs `Prop` для предикатов.** Предикаты как `σ → Prop` (математически чисто) или `σ → Bool` (вычислимо)? Для формальной теории лучше `Prop`; для связи с Python — `Bool`. Можно сделать оба: общий typeclass над `P` с `BooleanAlgebra P` + модель `σ → Bool` для вычислений.

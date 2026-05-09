import Semantics.Operators
import Semantics.Linear
import Semantics.StreamElim
import Semantics.Incremental

namespace ckt

section ckts

variable (Func : ∀ (a b : Type) [AddCommGroup a] [AddCommGroup b], Type)
variable (Func_denote : ∀ {a b : Type} [AddCommGroup a] [AddCommGroup b], Func a b → (a → b))

inductive ckt : ∀ (a b : Type) [AddCommGroup a] [AddCommGroup b], Type 1
  | delay {a : Type} [AddCommGroup a] : ckt a a
  | derivative {a : Type} [AddCommGroup a] : ckt a a
  | integral {a : Type} [AddCommGroup a] : ckt a a
  | incremental {a b : Type} [AddCommGroup a] [AddCommGroup b] (f : ckt a b) : ckt a b
  | lifting {a b : Type} [AddCommGroup a] [AddCommGroup b] (f : Func a b) : ckt a b
  | seq {a b c : Type} [AddCommGroup a] [AddCommGroup b] [AddCommGroup c]
      (f1 : ckt a b) (f2 : ckt b c) : ckt a c
  | par {a₁ b₁ a₂ b₂ : Type} [AddCommGroup a₁] [AddCommGroup a₂] [AddCommGroup b₁] [AddCommGroup b₂]
      (f1 : ckt a₁ b₁) (f2 : ckt a₂ b₂) : ckt (a₁ × a₂) (b₁ × b₂)
  | feedback {a b : Type} [AddCommGroup a] [AddCommGroup b] (F : ckt (a × b) b) : ckt a b

variable {a b c d : Type} [AddCommGroup a] [AddCommGroup b] [AddCommGroup c] [AddCommGroup d]

def denote {a b : Type} [AddCommGroup a] [AddCommGroup b] : ckt Func a b → stream a → stream b
  | ckt.delay => delay
  | ckt.derivative => D
  | ckt.integral => I
  | ckt.incremental f => (denote f)^Δ
  | ckt.lifting f => ↑↑(Func_denote f)
  | ckt.seq f1 f2 => λ s => denote f2 (denote f1 s)
  | ckt.par f1 f2 => uncurry_op (λ x1 x2 => sprod (denote f1 x1, denote f2 x2))
  | ckt.feedback F => λ s => fix (λ α => denote F (sprod (s, delay α)))

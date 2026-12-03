module

public import CubeJohnNirenberg.Algorithm

@[expose] public section

namespace CubeJohnNirenberg.AlgorithmC.LoopProof
variable {α β : Type}

abbrev Ctrl (β : Type) := Option (Option β) × Unit
def encode (o : Option β) : Ctrl β := (o.map some, ())
def next (o : Option β) : ForInStep (Ctrl β) :=
  match o with
  | some b => .done (some (some b), ())
  | _      => .yield (none, ())

/-- An early-return list loop returns precisely the first successful candidate. -/
theorem find_loop (xs : List α) (f : α → Option β)
    (action : α → Ctrl β → Id (ForInStep (Ctrl β)))
    (ok : ∀ x s, action x s = next (f x)) :
    forIn xs (none, ()) action = encode (xs.findSome? f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    cases hr : f x with
    | none => simpa [ok, hr, next, List.findSome?, Bind.bind, Pure.pure] using ih
    | some b => simp [ok, hr, next, encode, List.findSome?, Bind.bind, Pure.pure]

end CubeJohnNirenberg.AlgorithmC.LoopProof

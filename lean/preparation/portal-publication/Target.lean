import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (A : Type*) [NonUnitalCStarAlgebra A] (n : ℕ),
    let IsPositive : (Fin n → Fin n → A) → Prop := fun M =>
      (∀ j k, star (M j k) = M k j) ∧
        ∀ v : Fin n → A, ∃ b : A,
          star b * b =
            Finset.univ.sum (fun j : Fin n =>
              Finset.univ.sum (fun k : Fin n => M j k * v k * star (v j)))
    ∀ M N : Fin n → Fin n → A,
      IsPositive M → IsPositive N →
        IsPositive (fun j k => (2 : ℂ)⁻¹ • (M j k * N j k + N j k * M j k))

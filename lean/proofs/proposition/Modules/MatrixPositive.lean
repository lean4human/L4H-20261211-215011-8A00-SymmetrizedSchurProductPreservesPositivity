import Central

namespace CentralSchur
open scoped BigOperators CStarAlgebra
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {n : ℕ}

abbrev CM (A : Type*) (n : ℕ) := CStarMatrix (Fin n) (Fin n) A

instance : SMulCommClass ℝ (CM A n) (CM A n) where
  smul_comm r M N := by
    change (r : ℂ) • (M*N) = M*((r : ℂ) • N)
    exact (mul_smul_comm (r : ℂ) M N).symm

instance : IsScalarTower ℝ (CM A n) (CM A n) where
  smul_assoc r M N := by
    change ((r : ℂ) • M)*N = (r : ℂ) • (M*N)
    exact smul_mul_assoc _ _ _

noncomputable instance : NonUnitalIsometricContinuousFunctionalCalculus ℝ (CM A n) IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalIsometricContinuousFunctionalCalculus

instance : NonnegSpectrumClass ℝ (CM A n) := CStarAlgebra.instNonnegSpectrumClass'

theorem diagonal_nonneg (M : CM A n) (h : 0 ≤ M) (i : Fin n) : 0 ≤ M i i := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  rw [hB,CStarMatrix.mul_apply]
  exact Finset.sum_nonneg fun j _ => star_mul_self_nonneg (B j i)

theorem positive_with_zero_diagonal (M : CM A n) (h : 0 ≤ M) (hd : ∀ i, M i i=0) : M=0 := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  have hz : B=0 := by
    ext i j
    have hj := hd j
    rw [hB,CStarMatrix.mul_apply] at hj
    have hx : star (B i j)*B i j ≤ ∑ k, star (B k j)*B k j :=
      Finset.single_le_sum (fun k _ => star_mul_self_nonneg (B k j)) (Finset.mem_univ i)
    have he : star (B i j)*B i j=0 := le_antisymm (hx.trans_eq hj) (star_mul_self_nonneg _)
    exact star_mul_self_eq_zero.mp he
  rw [hB,hz,star_zero,zero_mul]

theorem matrix_positive_of_quadratic (M : CM A n) (hs : IsSelfAdjoint M)
    (h : ∀ v : Fin n → A, 0 ≤ ∑ j, ∑ k, star (v j) * M j k * v k) : 0 ≤ M := by
  let D := negPart M
  have hd : 0 ≤ D := CFC.negPart_nonneg _
  have hD : IsSelfAdjoint D := hd.isSelfAdjoint
  have hp : M = posPart M-D := (CFC.posPart_sub_negPart M hs).symm
  have hprod : D*M*D=-(D*D*D) := by
    rw [hp,mul_sub,show D*posPart M=0 from CFC.negPart_mul_posPart M,zero_sub,neg_mul]
  have hcube : 0 ≤ D*D*D := by
    have hcom : Commute (D*D) D := by show (D*D)*D=D*(D*D); exact mul_assoc _ _ _
    exact Commute.mul_nonneg (by simpa [hD.star_eq] using star_mul_self_nonneg D) hd hcom
  have hzdiag (i : Fin n) : (D*D*D) i i=0 := by
    have he := congrArg (fun X : CM A n => X i i) hprod
    have hq : 0 ≤ (D*M*D) i i := by
      rw [mul_assoc,CStarMatrix.mul_apply]
      simp only [CStarMatrix.mul_apply,Finset.mul_sum]
      have hsD (j : Fin n) : D i j=star (D j i) := (congrArg (fun X : CM A n => X i j) hD.star_eq).symm
      simp_rw [hsD, ← mul_assoc]
      exact h (fun j => D j i)
    have hle : 0 ≤ -(D*D*D) i i := by rw [← CStarMatrix.neg_apply, ← he]; exact hq
    exact le_antisymm (neg_nonneg.mp hle) (diagonal_nonneg _ hcube i)
  have hz := positive_with_zero_diagonal _ hcube hzdiag
  have hz' : (star (D*D))*(D*D)=0 := by
    rw [star_mul,hD.star_eq,←mul_assoc, hz,zero_mul]
  have h0 : D=0 := star_mul_self_eq_zero.mp (by rw [hD.star_eq]; exact star_mul_self_eq_zero.mp hz')
  rw [CStarAlgebra.nonneg_iff_isSelfAdjoint_and_negPart_eq_zero]
  exact ⟨hs,h0⟩

end CentralSchur

namespace CentralSchur
open scoped BigOperators CStarAlgebra
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {n : ℕ}

def diagonalScalar (a : A) : CM A n := CStarMatrix.ofMatrix (Matrix.diagonal fun _ => a)

omit [PartialOrder A] [StarOrderedRing A] in

theorem mul_diagonalScalar (M : CM A n) (a : A) (i j : Fin n) :
    (M*diagonalScalar (n:=n) a) i j=M i j*a := by
  simp [CStarMatrix.mul_apply,diagonalScalar,Matrix.diagonal_apply]

omit [PartialOrder A] [StarOrderedRing A] in

theorem diagonalScalar_mul (M : CM A n) (a : A) (i j : Fin n) :
    (diagonalScalar (n:=n) a*M) i j=a*M i j := by
  simp [CStarMatrix.mul_apply,diagonalScalar,Matrix.diagonal_apply]

theorem central_sqrt (M : CM A n) (h : ∀ i j x, M i j*x=x*M i j) :
    ∀ i j x, CFC.sqrt M i j*x=x*CFC.sqrt M i j := by
  intro i j x
  have hc : Commute M (diagonalScalar (n:=n) x) := by
    apply CStarMatrix.ext
    intro i j
    rw [mul_diagonalScalar,diagonalScalar_mul,h]
  have he := hc.cfcₙ_nnreal NNReal.sqrt
  change CFC.sqrt M * diagonalScalar x=diagonalScalar (n:=n) x*CFC.sqrt M at he
  have he' := congrArg (fun W : CM A n => W i j) he
  rw [mul_diagonalScalar,diagonalScalar_mul] at he'
  exact he'

theorem positive_matrix (M : Fin n → Fin n → A) (h : Positive M) :
    0 ≤ (CStarMatrix.ofMatrix (fun j k => M k j) : CM A n) := by
  apply matrix_positive_of_quadratic
  · apply CStarMatrix.ext
    intro i j
    exact h.1 i j
  · intro v
    obtain ⟨b,hb⟩ := h.2 (fun i => star (v i))
    have he : (∑ j, ∑ k, star (v j)*M k j*v k)=Form M (fun i => star (v i)) (fun i => star (v i)) := by
      unfold Form
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [← central_entry M h j k (star (v k)),star_star]
    change 0 ≤ ∑ j, ∑ k, star (v j)*M k j*v k
    rw [he,←hb]
    exact star_mul_self_nonneg _

end CentralSchur

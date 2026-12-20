import MatrixPositive

namespace CentralSchur
open scoped BigOperators
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {n : ℕ}

theorem gram (M : Fin n → Fin n → A) (h : Positive M) :
    ∃ B : CM A n, (∀ i j x, B i j*x=x*B i j) ∧
      ∀ j k, M j k=∑ l, star (B l k)*B l j := by
  let L : CM A n := CStarMatrix.ofMatrix (fun j k => M k j)
  have hn : 0 ≤ L := positive_matrix M h
  let B := CFC.sqrt L
  have hL : L=star B*B := by
    rw [(CFC.sqrt_nonneg L).isSelfAdjoint.star_eq]
    exact CStarAlgebra.nonneg_iff_eq_sqrt_mul_sqrt.mp hn
  refine ⟨B,central_sqrt L (fun i j => central_entry M h j i),?_⟩
  intro j k
  exact congrArg (fun X : CM A n => X k j) hL

theorem gram_product (M N : Fin n → Fin n → A) (hM : Positive M) (hN : Positive N) :
    Positive (fun j k => M j k*N j k) := by
  obtain ⟨B,hB,hMB⟩ := gram M hM
  obtain ⟨C,hC,hNC⟩ := gram N hN
  have hs (j k : Fin n) : star (M j k*N j k)=M k j*N k j := by
    rw [star_mul,hM.1,hN.1,central_entry M hM]
  refine ⟨hs,?_⟩
  intro v
  let w (l t : Fin n) := ∑ k, (star (B l k)*star (C t k))*v k
  have he : Form (fun j k => M j k*N j k) v v = ∑ l, ∑ t, w l t*star (w l t) := by
    let f (j k l t : Fin n) := (star (B l k)*B l j)*(star (C t k)*C t j)*v k*star (v j)
    calc
      _ = ∑ j, ∑ k, ∑ l, ∑ t, f j k l t := by
        unfold Form
        simp_rw [hMB,hNC,Finset.sum_mul,Finset.mul_sum]
        simp_rw [Finset.sum_mul]
        rfl
      _ = ∑ l, ∑ t, ∑ j, ∑ k, f j k l t := by
        calc
          _ = ∑ j, ∑ l, ∑ k, ∑ t, f j k l t :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ l, ∑ j, ∑ k, ∑ t, f j k l t := Finset.sum_comm
          _ = ∑ l, ∑ j, ∑ t, ∑ k, f j k l t :=
            Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro t _
        dsimp [w]
        simp only [star_sum,star_mul,star_star]
        simp_rw [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        dsimp [f]
        simp only [mul_assoc]
        rw [hB l j (star (C t k) * (C t j * (v k * star (v j))))]
        simp only [mul_assoc]
        rw [hC t j (v k * (star (v j) * B l j)), ← mul_assoc (v k), mul_assoc (v k * star (v j)), hB l j (C t j), mul_assoc (v k)]
  have hn : 0 ≤ Form (fun j k => M j k*N j k) v v := by
    rw [he]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_star_self_nonneg _
  obtain ⟨b,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hn
  exact ⟨b,hb.symm⟩

end CentralSchur

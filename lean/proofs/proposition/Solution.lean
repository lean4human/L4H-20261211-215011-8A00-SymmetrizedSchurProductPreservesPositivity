import Target
import Product

open CentralSchur

theorem wishpool_solution : wishpool_target_prop := by
  intro A inst n
  dsimp only
  intro M N hM hN
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hp : Positive (fun j k => M j k*N j k) := gram_product M N hM hN
  have e (j k : Fin n) : (2:ℂ)⁻¹ • (M j k*N j k+N j k*M j k) = M j k*N j k := by
    rw [← central_entry M hM j k (N j k),← two_smul ℂ,smul_smul]
    norm_num
  change Positive _
  have he : (fun j k => (2:ℂ)⁻¹ • (M j k*N j k+N j k*M j k)) =
    (fun j k => M j k*N j k) := funext fun j => funext (e j)
  rw [he]
  exact hp

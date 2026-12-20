import Mathlib

namespace CentralSchur
open scoped BigOperators

variable {A : Type*} [NonUnitalCStarAlgebra A] {n : ℕ}

def Form (M : Fin n → Fin n → A) (u v : Fin n → A) : A :=
  ∑ j, ∑ k, M j k * u k * star (v j)

def Positive (M : Fin n → Fin n → A) : Prop :=
  (∀ j k, star (M j k)=M k j) ∧
  ∀ v, ∃ b : A, star b*b=Form M v v

theorem form_add_left (M : Fin n → Fin n → A) (u v w : Fin n → A) :
    Form M (u+v) w=Form M u w+Form M v w := by
  simp [Form,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem form_add_right (M : Fin n → Fin n → A) (u v w : Fin n → A) :
    Form M u (v+w)=Form M u v+Form M u w := by
  simp [Form,Pi.add_apply,star_add,mul_add,Finset.sum_add_distrib]

theorem form_smul_left (M : Fin n → Fin n → A) (c : ℂ) (u v : Fin n → A) :
    Form M (c•u) v=c•Form M u v := by
  simp [Form,Pi.smul_apply,mul_smul_comm,smul_mul_assoc,Finset.smul_sum]

theorem form_smul_right (M : Fin n → Fin n → A) (c : ℂ) (u v : Fin n → A) :
    Form M u (c•v)=star c•Form M u v := by
  simp [Form,Pi.smul_apply,star_smul,mul_smul_comm,Finset.smul_sum]

theorem positive_selfadjoint (M : Fin n → Fin n → A) (h : Positive M) (v : Fin n → A) :
    star (Form M v v)=Form M v v := by
  obtain ⟨b,hb⟩ := h.2 v
  rw [←hb,star_mul,star_star]

theorem hermitian_form (M : Fin n → Fin n → A) (h : Positive M) (u v : Fin n → A) :
    star (Form M u v)=Form M v u := by
  have h1 := positive_selfadjoint M h (u+v)
  simp only [form_add_left,form_add_right,star_add,positive_selfadjoint M h] at h1
  have h2 := positive_selfadjoint M h (u+Complex.I•v)
  simp only [form_add_left,form_add_right,form_smul_left,form_smul_right,smul_add,
    star_add,star_smul,positive_selfadjoint M h] at h2
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  simp only [hI, star_neg, neg_neg] at h2
  have e1 : star (Form M u v)+star (Form M v u)=Form M u v+Form M v u := by
    linear_combination (norm := abel) h1
  have e2 : Complex.I • (star (Form M u v)-star (Form M v u)) =
      Complex.I • (Form M v u-Form M u v) := by
    linear_combination (norm := module) h2
  have e2' : star (Form M u v)-star (Form M v u)=Form M v u-Form M u v :=
    smul_right_injective A Complex.I_ne_zero e2
  have e : (2:ℂ) • (star (Form M u v)-Form M v u)=0 := by
    linear_combination (norm := module) e1+e2'
  exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left (by norm_num))

end CentralSchur

namespace CentralSchur
open scoped BigOperators
variable {A : Type*} [NonUnitalCStarAlgebra A] {n : ℕ}

theorem form_single (M : Fin n → Fin n → A) (j k : Fin n) (x y : A) :
    Form M (Pi.single k x) (Pi.single j y)=M j k*x*star y := by
  classical
  unfold Form
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

theorem commutes_products (M : Fin n → Fin n → A) (h : Positive M) (j k : Fin n) (x y : A) :
    M j k*(x*y)=(x*y)*M j k := by
  have e := hermitian_form M h (Pi.single j (star y)) (Pi.single k x)
  rw [form_single,form_single,star_mul,star_mul,h.1,star_star] at e
  simpa only [mul_assoc,star_star] using e.symm

theorem central_entry (M : Fin n → Fin n → A) (h : Positive M) (j k : Fin n) (x : A) :
    M j k*x=x*M j k := by
  let c := M j k*x-x*M j k
  have hc (y z : A) : c*(y*z)=0 := by
    dsimp [c]
    rw [sub_mul,mul_assoc,mul_assoc,commutes_products M h j k x (y*z),
      commutes_products M h j k y z]
    simp [mul_assoc]
  have e := hc (star c) c
  have e' : (star c*c)*(star c*c)=0 := by
    calc
      _ = star c*(c*(star c*c)) := by simp only [mul_assoc]
      _ = 0 := by rw [e,mul_zero]
  have e'' : star (star c*c)*(star c*c)=0 := by simpa only [star_mul,star_star] using e'
  have hz : star c*c=0 := star_mul_self_eq_zero.mp e''
  exact sub_eq_zero.mp (star_mul_self_eq_zero.mp hz)

end CentralSchur

import Spectral
import Dual
noncomputable section
namespace F16
open Finset
open scoped ComplexConjugate
variable {S H : Type*} [Fintype S] [Fintype H]

lemma normalized {A : S → H → ℕ} {B : H → ℕ} (h : ¬ Pass A B) (len : 3 ≤ size B) :
    ∃ v : H → ℝ, (∀ a, 1/2 < v a) ∧ 1 < price v B ∧
      ∀ s, 2 * price v B - 1 < price v (A s) := by
  obtain ⟨d,l,hl,hd,hB,hA⟩ := exponent_gap h len
  let v := fun a => d a / (2*l)
  have he (C : H → ℕ) : price v C = price d C / (2*l) := by
    simp [price,v,div_mul_eq_mul_div, sum_div]
  have hp : 0 < 2*l := by positivity
  refine ⟨v, fun a => (lt_div_iff₀ hp).mpr (by linarith [hd a]),?_,fun s => ?_⟩
  · rw [he,lt_div_iff₀ hp,one_mul]; exact hB
  · rw [he,he]
    field_simp
    linarith [hA s]

def Table.len (B : Table H) : ℕ := ∑ a, B.count a

lemma real_term (B : Table H) (u : H → ℝ) :
    (term B (fun a => -(u a : ℂ))).re = (-1:ℝ)^B.len * monoTerm B.count u := by
  have h : term B (fun a => -(u a : ℂ)) = (((-1:ℝ)^B.len * monoTerm B.count u : ℝ) : ℂ) := by
    simp only [term,Table.len,monoTerm,Complex.ofReal_pow,Complex.ofReal_neg,
      Complex.ofReal_prod,map_neg,Complex.conj_ofReal,← pow_add,
      ← Finset.prod_pow_eq_pow_sum,← prod_mul_distrib,← mul_pow,neg_one_mul,Table.count]
  rw [h,Complex.ofReal_re]

variable [Group H]
def axis (n : ℕ) (v : H → ℝ) (x : Fin n × H) (a : H) : ℂ :=
  -(((n:ℝ) ^ (-v (x.2⁻¹ * a)) : ℝ) : ℂ)

omit [Fintype H] in
lemma axis_shift (n : ℕ) (v : H → ℝ) : IsShift (axis n v) := by
  intro t
  refine ⟨Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft t),fun x a => ?_⟩
  simp [axis,mul_assoc]

lemma axis_energy (n : ℕ) (hn : 0 < (n:ℝ)) (v : H → ℝ) (a : H) :
    ∑ x, ‖axis n v x a‖^2 = ∑ t, (n:ℝ) ^ (1 - 2*v t) := by
  rw [Fintype.sum_prod_type]
  simp only [axis,norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_sum]
  apply Fintype.sum_equiv ((Equiv.inv H).trans (Equiv.mulRight a))
  intro t
  change (n:ℝ) * ((n:ℝ) ^ (-v (t⁻¹*a)))^2 = (n:ℝ) ^ (1 - 2*v (t⁻¹*a))
  rw [show 1 - 2*v (t⁻¹*a) = -v (t⁻¹*a) + -v (t⁻¹*a) + 1 by ring,
      Real.rpow_add_one hn.ne',Real.rpow_add hn,sq,mul_comm]

def weight (v : H → ℝ) (B : Table H) (t : H) := price v (fun a => B.count (t*a))

lemma axis_eval (n : ℕ) (hn : 0 < (n:ℝ)) (v : H → ℝ) (B : Table H) :
    moment B (axis n v) = (-1:ℝ)^B.len * ∑ t, (n:ℝ) ^ (1-weight v B t) := by
  rw [moment,Fintype.sum_prod_type]
  have h (x : Fin n) (t : H) : (term B (axis n v (x,t))).re =
      (-1:ℝ)^B.len * (n:ℝ) ^ (-weight v B t) := by
    unfold axis
    rw [real_term]
    congr 1
    unfold monoTerm weight price
    rw [← sum_neg_distrib,Real.rpow_sum_of_pos hn]
    symm
    apply Fintype.prod_equiv (Equiv.mulLeft t)
    intro a
    simp only [Equiv.coe_mulLeft,inv_mul_cancel_left, ← neg_mul]
    rw [Real.rpow_mul_natCast hn.le]
  simp_rw [h]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,mul_left_comm]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  rw [sub_eq_add_neg,Real.rpow_add hn,Real.rpow_one]
end F16

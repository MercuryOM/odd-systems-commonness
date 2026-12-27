import F16
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace Two
open Finset F16
open scoped ComplexConjugate
variable {p d k : ℕ} [Fact p.Prime]
abbrev V (p d : ℕ) := Fin d → ZMod p

def ch (x y : V p d) : ℂ := ∏ j, ZMod.stdAddChar (x j * y j)

lemma ch_add (x y t : V p d) : ch (x+y) t = ch x t * ch y t := by
  simp [ch,add_mul,AddChar.map_add_eq_mul,prod_mul_distrib]
lemma ch_swap (x y : V p d) : ch x y = ch y x := by simp [ch,mul_comm]
@[simp] lemma ch_zero (x : V p d) : ch 0 x = 1 := by simp [ch]
@[simp] lemma ch_norm (x y : V p d) : ‖ch x y‖ = 1 := by
  simp [ch,norm_prod,ZMod.stdAddChar_apply]
lemma ch_neg (x y : V p d) : ch (-x) y = conj (ch x y) := by
  apply mul_left_cancel₀ (show ch x y ≠ 0 by rw [← norm_ne_zero_iff]; simp)
  rw [← ch_add,add_neg_cancel,ch_zero,Complex.mul_conj',ch_norm]
  simp

lemma scalar_zero (a : ZMod p) (ha : a ≠ 0) : ∑ y, ZMod.stdAddChar (a*y) = 0 :=
  AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p ha)

lemma ch_vanish (x : V p d) (h : x ≠ 0) : ∑ y, ch x y = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  unfold ch
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => ZMod p) (fun i y => ZMod.stdAddChar (x i*y))]
  exact prod_eq_zero (mem_univ i) (scalar_zero _ hi)

lemma ch_sum (x : V p d) :
    ∑ y, ch x y = if x = 0 then (Fintype.card (V p d) : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  exact ch_vanish _ h

lemma ch_pair (x z : V p d) :
    ∑ y, ch x y * ch (-z) y = if x = z then (Fintype.card (V p d):ℂ) else 0 := by
  simp_rw [← ch_add]
  simp only [ch_sum,add_neg_eq_zero]
  
def fourier (g : V p d → ℝ) (x : V p d) :=
  (∑ y, (g y : ℂ) * ch (-x) y) / (Fintype.card (V p d) : ℂ)

lemma fourier_neg (g : V p d → ℝ) (x : V p d) : fourier g (-x) = conj (fourier g x) := by
  simp [fourier,ch_neg,map_sum]

lemma inversion (g : V p d → ℝ) (y : V p d) :
    (g y : ℂ) = ∑ x, fourier g x * ch x y := by
  have hp : (Fintype.card (V p d) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold fourier
  simp_rw [div_mul_eq_mul_div,sum_mul]
  rw [← sum_div,sum_comm]
  have h (z : V p d) : (∑ x, g z * ch (-x) z * ch x y) =
      (g z : ℂ) * (if z = y then (Fintype.card (V p d):ℂ) else (0:ℂ)) := by
    have aux (x : V p d) : ch (-x) z * ch x y = conj (ch z x * ch (-y) x) := by
      simp only [ch_neg,map_mul,starRingEnd_self_apply,ch_swap z x,ch_swap y x]
    simp_rw [mul_assoc,aux]
    rw [← mul_sum,← map_sum,ch_pair]
    split <;> simp
  simp_rw [h]
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,mul_div_cancel_right₀ _ hp]
lemma odd_rest (a b : ℕ) (h : Odd (a + b)) (ha : Even a) : Odd b := by
  rcases h with ⟨k, hk⟩
  rcases ha with ⟨r, hr⟩
  refine ⟨k - r, ?_⟩
  omega

lemma slope_zero {K : Type} [Field K] (a b u v : K) (ha : a ≠ 0) (h : a*u + b*v = 0) :
    u = -(b/a)*v := by
  field_simp [ha]
  linear_combination h
end Two

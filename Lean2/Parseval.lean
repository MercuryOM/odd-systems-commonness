import Rows
noncomputable section
namespace F16
open Finset
open scoped ComplexConjugate
variable {G F : Type} [Fintype G] [Fintype F]

omit [Fintype F] in
def Orthogonal (χ : F → G → ℂ) := ∀ a b, a ≠ b →
  (∑ y, χ a y * conj (χ b y)) = 0

theorem parseval [Nonempty G] (χ : F → G → ℂ)
    (orth : Orthogonal χ) (un : ∀ a y, ‖χ a y‖ = 1)
    (w : F → ℂ) (g : G → ℝ) (recon : ∀ y, (g y : ℂ) = ∑ a, w a * χ a y)
    (hg : ∀ y, |g y| ≤ 1) : ∑ a, ‖w a‖^2 ≤ 1 := by
  classical
  have h (a : F) : ∑ y, (w a * χ a y) * conj (g y : ℂ) =
      (Fintype.card G : ℂ) * (‖w a‖:ℂ)^2 := by
    simp_rw [recon,map_sum,mul_sum]
    rw [sum_comm,sum_eq_single a]
    · simp [map_mul,mul_mul_mul_comm (w a) _ (conj (w a)),Complex.mul_conj',un]
    · intro b _ hb
      simp only [map_mul,mul_mul_mul_comm (w a) _ (conj (w b)),← mul_sum,orth a b hb.symm,mul_zero]
    · simp
  have eq : (∑ y, (g y)^2 : ℝ) = (Fintype.card G : ℝ) * ∑ a, ‖w a‖^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_natCast]
    rw [mul_sum]
    simp_rw [← h]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← sum_mul,← recon,Complex.conj_ofReal,sq]
  have le : ∑ y, (g y)^2 ≤ (Fintype.card G:ℝ) := by
    calc
      _ ≤ ∑ _ : G, (1:ℝ)^2 := sum_le_sum fun y _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg y) _
      _ = _ := by simp
  rw [eq] at le
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (show 0 < (Fintype.card G:ℝ) by
    exact_mod_cast Fintype.card_pos)

theorem energy [Nonempty G] (χ : Option F → G → ℂ) (orth : Orthogonal χ)
    (un : ∀ a y, ‖χ a y‖ = 1) (unit : ∀ y, χ none y = 1)
    (g : G → ℝ) (m : ℝ) (c : F → ℂ)
    (recon : ∀ y, (g y : ℂ) = m + ∑ a, c a * χ (some a) y)
    (hg : ∀ y, |g y| ≤ 1) :
    |m| ≤ 1 ∧ m^2 + ∑ x, ‖c x‖^2 ≤ 1 := by
  have h := parseval χ orth un (coeff m c) g
    (fun y => by rw [recon,Fintype.sum_option]; simp [coeff,unit]) hg
  rw [Fintype.sum_option] at h
  simp only [coeff,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  exact ⟨by nlinarith [sq_abs m,show 0 ≤ ∑ x, ‖c x‖^2 from sum_nonneg fun _ _ => sq_nonneg _],h⟩
end F16

import Clipping
import Criterion
noncomputable section
namespace F16
open Finset Real Filter Topology
variable {H : Type} [Fintype H]

lemma savings {v : H → ℝ} (hv : ∀ a, 1/2 < v a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, δ + 1/2 < v a := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ a, δ + 1/2 < v a := by
    rw [eventually_all]
    intro a
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < v a - 1/2 by linarith [hv a]))] with x hx
    exact lt_sub_iff_add_lt.mp hx
  exact (eventually_mem_nhdsWithin.and h).exists

lemma coordinate_cap (v : H → ℝ) {δ : ℝ} (hv : ∀ a, δ + 1/2 < v a) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, |y| ≤ 2 * ∑ a, (n:ℝ)^(-v a) →
      ((n:ℝ)^δ * y)^2 ≤ 1/(n:ℝ) := by
  have h := (vanish (a := fun a => δ + 1/2 - v a) (fun a => sub_neg.mpr (hv a)))
  filter_upwards [eventually_gt_atTop 0,h.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
    with n hn hs
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  change ∑ a, (n:ℝ)^(δ + 1/2 - v a) < 1/2 at hs
  have he (a : H) : (n:ℝ)^(δ + 1/2 - v a) = (n:ℝ)^(δ+1/2) * (n:ℝ)^(-v a) :=
    Real.rpow_add hp _ _
  simp_rw [he] at hs
  rw [← mul_sum] at hs
  intro y hy
  have hn' : 0 < (n:ℝ)^(δ+1/2) := Real.rpow_pos_of_pos hp _
  have hy' : |(n:ℝ)^(δ+1/2) * y| ≤ 1 := by
    rw [abs_mul,abs_of_pos hn']
    linarith [mul_le_mul_of_nonneg_left hy hn'.le]
  rw [Real.rpow_add hp,mul_right_comm,← Real.sqrt_eq_rpow] at hy'
  have aux : (((n:ℝ)^δ * y) * √(n:ℝ))^2 ≤ 1 :=
    by rw [← sq_abs]; nlinarith [abs_nonneg (((n:ℝ)^δ * y) * √(n:ℝ))]
  rw [mul_pow,Real.sq_sqrt hp.le] at aux
  exact (le_div_iff₀ hp).mpr aux

lemma error_small (k : ℕ) (M : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
    2*(3*(n:ℝ))^k * ((k:ℝ) * (exp (-(1/2)*(n:ℝ)^δ) * (exp 1 + exp 1))) <
      margin k/4 * ((n:ℝ) ^ (1-M))^2 := by
  let q := ((k:ℝ) - 2*(1-M)) / δ
  let K := 2*3^k * ((k:ℝ)*(exp 1 + exp 1))
  have trans := (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h : Tendsto (fun n : ℕ => K * (((n:ℝ)^δ)^q * exp (-(1/2)*(n:ℝ)^δ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q (1/2)
      (by norm_num)).comp trans).const_mul K
  have pos : 0 < margin k/4 := by unfold margin; positivity
  filter_upwards [eventually_gt_atTop 0, h.eventually (gt_mem_nhds pos)] with n hn he
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have eq : ((n:ℝ)^δ)^q * ((n:ℝ) ^ (1-M))^2 = (n:ℝ)^k := by
    rw [sq,← Real.rpow_mul hp.le,← Real.rpow_add hp,← Real.rpow_add hp]
    have hq : δ*q + (1-M+(1-M)) = k := by
      unfold q
      rw [mul_div_cancel₀ _ hd.ne']
      ring
    rw [hq,Real.rpow_natCast]
  change K * (((n:ℝ)^δ)^q * exp (-(1/2)*(n:ℝ)^δ)) < margin k/4 at he
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_right he (sq_pos_of_pos (Real.rpow_pos_of_pos hp (1-M))))
  rw [mul_pow,← eq]
  unfold K
  ring
end F16

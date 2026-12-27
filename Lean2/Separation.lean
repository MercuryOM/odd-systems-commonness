import LP
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

noncomputable section
namespace F16
open Finset Set Filter Topology
variable {S H : Type*} [Fintype S] [Fintype H]
def Mixture (v : S → H → ℝ) (x : H → ℝ) := ∃ w : S → ℝ, (∀ i, 0 ≤ w i) ∧
  (∑ i, w i = 1) ∧ ∀ a, ∑ i, w i * v i a ≤ x a

lemma separate {v : S → H → ℝ} {x : H → ℝ} (h : ¬ Mixture v x) :
    ∃ d : H → ℝ, (∀ a, 0 ≤ d a) ∧ ∀ i, ∑ a, d a * x a < ∑ a, d a * v i a := by
  classical
  have dis : Disjoint (Iic x) (convexHull ℝ (Set.range v)) := by
    apply Set.disjoint_left.mpr
    intro y hy hy'
    rw [convexHull_range_eq_exists_affineCombination] at hy'
    obtain ⟨s,w,hw,hw1,eq⟩ := hy'
    rw [affineCombination_eq_linear_combination _ _ _ hw1] at eq
    subst y
    apply h
    refine ⟨fun i => if i ∈ s then w i else 0, fun i => ?_, ?_, fun a => ?_⟩
    · dsimp only
      split_ifs with hi
      · exact hw i hi
      exact le_rfl
    · simpa [← sum_filter] using hw1
    · have hh := (show ∑ i ∈ s, w i • v i ≤ x from hy) a
      simpa [ite_mul, ← sum_filter, Finset.sum_apply] using hh
  obtain ⟨f,u,t,hf,hut,hv⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic x) isClosed_Iic (convex_convexHull ℝ _) ((finite_range v).isCompact_convexHull ℝ) dis
  let e := fun a : H => (Pi.single a (1:ℝ) : H → ℝ)
  let d := fun a => f (e a)
  have hx := hf x self_mem_Iic
  have he (y : H → ℝ) : f y = ∑ a, d a * y a := by
    have hh : ∑ a, y a • e a = y := by
      ext b
      simp [e,Pi.single_apply]
    calc
      _ = f (∑ a, y a • e a) := congrArg f hh.symm
      _ = _ := by simp [map_sum,d,mul_comm]
  refine ⟨d, fun a => ?_, fun i => ?_⟩
  · by_contra! hn
    let l := (u - f x) / (- d a)
    have hl : 0 ≤ l := div_nonneg (sub_nonneg.mpr hx.le) (neg_nonneg.mpr hn.le)
    have hp : 0 ≤ e a := by intro b; simp [e,Pi.single_apply]; split <;> norm_num
    have hc := hf (x - l • e a) (sub_le_self x (smul_nonneg hl hp))
    rw [map_sub,map_smul,smul_eq_mul] at hc
    have hl' : l * (-d a) = u - f x := div_mul_cancel₀ _ (by linarith)
    change f x - l * d a < u at hc
    linarith
  · rw [← he, ← he]
    exact hx.trans (hut.trans (hv _ (subset_convexHull ℝ _ (mem_range_self i))))

lemma positive_separate {v : S → H → ℝ} {x : H → ℝ} (h : ¬ Mixture v x) :
    ∃ d : H → ℝ, (∀ a, 0 < d a) ∧ ∀ i, ∑ a, d a * x a < ∑ a, d a * v i a := by
  obtain ⟨d,hd,hv⟩ := separate h
  have near : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), ∀ i, ∑ a, (d a+t)*x a < ∑ a, (d a+t)*v i a := by
    rw [eventually_all]
    intro i
    refine (isOpen_lt (f := fun t : ℝ => ∑ a, (d a+t)*x a) (g := fun t : ℝ => ∑ a, (d a+t)*v i a) (by fun_prop) (by fun_prop)).eventually_mem ?_
    simpa [Set.mem_ofPred_eq] using hv i
  obtain ⟨t,ht,hv'⟩ := (eventually_mem_nhdsWithin.and (near.filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 _))).exists
  exact ⟨fun a => d a + t,fun a => add_pos_of_nonneg_of_pos (hd a) ht,hv'⟩
end F16

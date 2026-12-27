import Scale
noncomputable section
namespace F16
open Finset Real Filter Topology
variable {H I J Y : Type} [Fintype H] [Group H] [Fintype I] [Fintype J] [Fintype Y]
variable {Ω : ℕ → Type} [∀ d, Fintype (Ω d)] {k : ℕ}
variable (L : ∀ d, Ω d → Fin k → (Fin d → Y))
variable (r : I → ℕ) (b : J → ℕ) (A : J → Table H) (B : I → Table H)

def AllCommon := ∀ d, 0 < d → Common (L d)

def Expansion := ∀ d, 0 < d → ∀ g : (Fin d → Y) → ℝ, (∀ x, |g x| ≤ 1) →
  ∃ (X : Type) (_ : Fintype X) (z : X → H → ℂ) (m : ℝ), |m| ≤ 1 ∧ IsShift z ∧
    (∀ a, m^2 + ∑ x, ‖z x a‖^2 ≤ 1) ∧
    score (L d) g = gap k r b m (fun i => moment (B i) z) (fun j => moment (A j) z)

def AxisFormula := ∀ (v : H → ℝ) (M : ℝ), (∀ t, 1/2 < v t) → 1 < M →
  ∃ᶠ n : ℕ in atTop, ∃ (d : ℕ) (f : Y → ℝ), 0 < d ∧ d ≤ n ∧ avg f = 0 ∧
    (∀ y, |f y| ≤ 2 * ∑ a, (n:ℝ)^(-v a)) ∧
    score (L d) (fun x => drift k M n + totalY f x) =
      gap k r b (drift k M n) (fun i => moment (B i) (axis n v))
        (fun j => moment (A j) (axis n v))

omit [Fintype Y] in
theorem sufficient_of_expansion (hex : Expansion L r b A B)
    (safe : SpectralSafe k r b A B) : AllCommon L := by
  intro d hd g hg
  obtain ⟨X,inst,z,m,hm,hz,h2,e⟩ := hex d hd g hg
  rw [e]
  exact safe X z m hm hz h2

variable [Nonempty Y]

theorem failure_witness (hu : ∀ d, 0 < d → UniformCols (L d)) (ax : AxisFormula L r b A B)
    (odd : ∀ j, Odd (B j).len) (i : I) (hi : 1 ≤ r i)
    (fail : ¬ Pass (translated A) (B i).count) (len : 3 ≤ size (B i).count) :
    ∃ d, 0 < d ∧ ∃ g, (∀ x, |g x| ≤ 1) ∧ score (L d) g < 0 := by
  obtain ⟨v,M,hM,hv,hneg⟩ := axes_negative k r b A B odd i hi fail len
  obtain ⟨δ,hδ,hs⟩ := savings hv
  have small : Tendsto (drift k M) atTop (𝓝 0) := by
    unfold drift
    simpa using (decay (show 1-M < 0 from sub_neg.mpr hM)).const_mul (margin k)
  have ev : ∀ᶠ n : ℕ in atTop, 1 ≤ (n:ℝ) ∧ |drift k M n| ≤ 1/2 := by
    filter_upwards [eventually_ge_atTop 1,small.eventually (gt_mem_nhds
      (show (0:ℝ) < 1/2 by norm_num))] with n hn hd
    have nn : 0 ≤ drift k M n := by unfold drift margin; positivity
    exact ⟨by exact_mod_cast hn,by rw [abs_of_nonneg nn]; exact le_of_lt hd⟩
  obtain ⟨n,⟨d,f,hd,hdn,center,hf,id⟩,⟨hn,hm⟩,⟨_,_,neg⟩,cap,err⟩ :=
    ((ax v M hv hM).and_eventually (ev.and (hneg.and
      ((coordinate_cap v hs).and (error_small k M hδ))))).exists
  let g := fun x : Fin d → Y => drift k M n + totalY f x
  refine ⟨d,hd,clip ∘ g,fun x => clipped _,?_⟩
  have le := clip_estimate (L d) (hu d hd) f center
    (Real.one_le_rpow hn hδ.le) hm hn hdn (fun y => cap _ (hf y))
  apply lt_of_le_of_lt le
  rw [id]
  exact (add_lt_add neg err).trans_eq (by ring)

theorem common_iff_of_formulas (odd : Odd k)
    (hr : ∀ i, 1 ≤ r i) (hb : ∀ j, 1 ≤ b j) (tot : (∑ i, r i) + ∑ j, b j = k)
    (ha : ∀ j, size (A j).count = (k:ℝ) - b j)
    (ht : ∀ i, size (B i).count = (k:ℝ) - r i)
    (targetOdd : ∀ i, Odd (B i).len) (len : ∀ i, 3 ≤ size (B i).count)
    (paired : ∀ j, (A j).Paired)
    (hu : ∀ d, 0 < d → UniformCols (L d)) (hex : Expansion L r b A B)
    (ax : AxisFormula L r b A B) :
    AllCommon L ↔ ∀ i, Pass (translated A) (B i).count := by
  constructor
  · intro h i
    by_contra fail
    obtain ⟨d,hd,g,hg,neg⟩ :=
      failure_witness L r b A B hu ax targetOdd i (hr i) fail (len i)
    exact (h d hd g hg).not_gt neg
  · intro passes
    exact sufficient_of_expansion L r b A B hex
      ((spectral_iff k odd r b hr hb tot A B ha ht targetOdd len paired).mpr passes)
end F16

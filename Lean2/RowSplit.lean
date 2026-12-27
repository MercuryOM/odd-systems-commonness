import Tables
noncomputable section
namespace Two
open Finset F16
open scoped Classical
variable {p k d : ℕ} [Fact p.Prime]
def whole (M : Mat p k) (u : U p d) := u ≠ 0 ∧ ∀ i, row M u i ≠ 0

def W (M : Mat p k) (w : V p d → ℂ) (u : U p d) := ∏ i, w (row M u i)

lemma row_sum (M : Mat p k) (hz : M.nz) (w : V p d → ℂ) :
    (∑ u, W M w u) = w 0 ^ k + (∑ u ∈ univ.filter (whole M), W M w u) +
      ∑ t : Dir M, ∑ x : Nonzero p d, W M w (ray t.val x.val) := by
  rw [← dir_sum M hz, sum_filter, sum_filter]
  have e : w 0 ^ k = ∑ u : U p d, if u = 0 then W M w u else 0 := by
    simp [W,row]
  rw [e,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  by_cases hu : u = 0
  · simp [hu,whole,partialRow]
  by_cases h : ∃ i, row M u i = 0
  · have hn : ¬ whole M u := fun f => h.elim fun i hi => (f.2 i) hi
    simp [hu,hn,partialRow,h]
  have hw : whole M u := ⟨hu,fun i e => h ⟨i,e⟩⟩
  simp [hu,hw,partialRow,h]

variable {F : Type} [Fintype F]
structure Frame (p d : ℕ) [Fact p.Prime] (F : Type) where
  e : Option F → V p d
  inj : Function.Injective e
  zero : e none = 0
  pos : F → H p → F
  neg : F → H p → F
  pos_eq : ∀ x a, e (some (pos x a)) = val a • e (some x)
  neg_eq : ∀ x a, e (some (neg x a)) = (-val a) • e (some x)
  outside : ∀ y : Nonzero p d, (∀ x, e (some x) ≠ y.val) →
    ∀ b : ZMod p, b ≠ 0 → ∀ a, e a ≠ b • y.val

omit [Fintype F] in
lemma Frame.ne (R : Frame p d F) (x : F) : R.e (some x) ≠ 0 := by
  rw [← R.zero]
  exact fun h => Option.some_ne_none x (R.inj h)

lemma Frame.point (R : Frame p d F) (hp : 2 < p) (M : Mat p k)
    (m : ℝ) (c : F → ℂ) (t : Dir M) (x : F) :
    W M (extend R.e (coeff m c)) (ray t.val (R.e (some x))) =
      (m:ℂ) ^ r M t * slice (tab M t) (R.pos x) (R.neg x) c := by
  let w := extend R.e (coeff m c)
  have e : w 0 = (m:ℂ) := by rw [← R.zero]; exact extend_eq R.e R.inj (coeff m c) none
  unfold W
  simp_rw [ray_row]
  rw [group_product hp M t (fun b => w (b • R.e (some x)))]
  simp only [zero_smul,e]
  unfold slice
  congr 1
  apply prod_congr rfl
  intro a _
  rw [← R.pos_eq,← R.neg_eq]
  unfold w
  rw [extend_eq _ R.inj,extend_eq _ R.inj]
  rfl

lemma Frame.fiber (R : Frame p d F) (hp : 2 < p) (M : Mat p k) (hr : M.rank)
    (m : ℝ) (c : F → ℂ) (t : Dir M) :
    (∑ y : Nonzero p d, W M (extend R.e (coeff m c)) (ray t.val y.val)) =
      (m:ℂ) ^ r M t * ∑ x, slice (tab M t) (R.pos x) (R.neg x) c := by
  let f := fun x => (⟨R.e (some x),R.ne x⟩ : Nonzero p d)
  have hin : Function.Injective f := fun _ _ h => Option.some.inj (R.inj (congrArg Subtype.val h))
  rw [mul_sum]
  symm
  apply Fintype.sum_of_injective f hin
  · intro y hy
    have ho : ∀ x, R.e (some x) ≠ y.val := fun x h => hy ⟨x,Subtype.ext h⟩
    have hh : row M (ray t.val y.val) ≠ 0 :=
      mt (row_zero M hr _).mp (ray_ne _ y)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hh
    have hb : proj M t.val i ≠ 0 := by
      intro h
      apply hi
      rw [ray_row,h,zero_smul]; rfl
    unfold W
    apply prod_eq_zero (mem_univ i)
    rw [ray_row]
    exact extend_out _ _ _ (R.outside y ho _ hb)
  · intro x
    exact (R.point hp M m c t x).symm

lemma extend_nonzero (R : Frame p d F) (m : ℝ) (c : F → ℂ)
    {x : V p d} (hx : x ≠ 0) : extend R.e (coeff m c) x = extend R.e (coeff 0 c) x := by
  simp [extend,Fintype.sum_option,R.zero,Ne.symm hx,coeff]

lemma extend_neg (R : Frame p d F) (c : F → ℂ) (x : V p d) :
    extend R.e (coeff 0 (-c)) x = -extend R.e (coeff 0 c) x := by
  unfold extend
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro a _
  cases a <;> simp [coeff]
  split <;> simp

theorem Frame.split (R : Frame p d F) (hp : 2 < p) (M : Mat p k) (hr : M.rank) (hz : M.nz) :
    SplitRows (enum M d) (fun a => ch (R.e a)) R.pos R.neg (ri M) (bj M) (A M) (B M) := by
  refine ⟨fun c => ∑ u ∈ univ.filter (whole M), W M (extend R.e (coeff 0 c)) u,fun c => ?_,fun m c => ?_⟩
  · rw [mul_sum]
    apply sum_congr rfl
    intro u _
    unfold W
    simp_rw [extend_neg]
    rw [prod_neg,card_univ,Fintype.card_fin]
  rw [contraction_rows M hr R.e]
  change (∑ u, W M (extend R.e (coeff m c)) u) = _
  rw [row_sum M hz]
  have h : extend R.e (coeff m c) 0 = (m:ℂ) := by
    rw [← R.zero,extend_eq _ R.inj]; rfl
  have he : (∑ u ∈ univ.filter (whole M), W M (extend R.e (coeff m c)) u) =
      ∑ u ∈ univ.filter (whole M), W M (extend R.e (coeff 0 c)) u := by
    apply sum_congr rfl
    intro u hu
    exact prod_congr rfl fun i _ => extend_nonzero R m c ((mem_filter.mp hu).2.2 i)
  rw [h,he,split_sum M]
  simp_rw [R.fiber hp M hr]
  rw [← add_assoc]
  rfl
end Two

import Directions
import Signs
noncomputable section
namespace Two
open Finset F16
variable {p d k : ℕ} [Fact p.Prime]
def mult (M : Mat p k) (t : Dir M) (a : ZMod p) : ℕ :=
  #{i | proj M t.val i = a}
def r (M : Mat p k) (t : Dir M) := mult M t 0
def tab (M : Mat p k) (t : Dir M) : Table (H p) :=
  ⟨fun a => mult M t (val a),fun a => mult M t (-val a)⟩

lemma fibers {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) :
    (∑ b, #{a | f a = b}) = Fintype.card α := by
  simpa using sum_fiberwise (univ : Finset α) f (fun _ => (1:ℕ))

lemma length (hp : 2 < p) (M : Mat p k) (t : Dir M) :
    r M t + (tab M t).len = k := by
  have he := Fintype.sum_bijective code (code_bij hp) (fun x => mult M t (code x))
    (mult M t) (fun _ => rfl)
  have hk : ∑ a, mult M t a = k := by simpa [mult] using fibers (proj M t.val)
  rw [hk,Fintype.sum_option,Fintype.sum_prod_type] at he
  simpa [r,Table.len,Table.count,tab,Fintype.sum_bool,code,signed,val,add_comm] using he

lemma size_tab (hp : 2 < p) (M : Mat p k) (t : Dir M) :
    size (tab M t).count = (k:ℝ) - r M t := by
  have e : (r M t:ℝ) + size (tab M t).count = k := by
    unfold size
    exact_mod_cast length hp M t
  linarith

lemma r_pos (M : Mat p k) (hz : M.nz) (t : Dir M) : 1 ≤ r M t := by
  obtain ⟨i,hi⟩ := t.property
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,(proj_iff M hz _ i).mpr hi⟩⟩

lemma r_sum (M : Mat p k) (hz : M.nz) : (∑ t : Dir M, r M t) = k := by
  let f := fun i => (⟨direction M i,⟨i,rfl⟩⟩ : Dir M)
  have e (t : Dir M) : r M t = #{i | f i = t} := by
    unfold r mult
    congr 1
    ext i
    simp only [mem_filter,proj_iff M hz,Subtype.ext_iff,f]
  simp_rw [e]
  rw [fibers,Fintype.card_fin]

abbrev I (M : Mat p k) := {t : Dir M // ¬ Odd (r M t)}
abbrev J (M : Mat p k) := {t : Dir M // Odd (r M t)}
def A (M : Mat p k) (j : J M) := tab M j.val
def B (M : Mat p k) (i : I M) := tab M i.val
def ri (M : Mat p k) (i : I M) := r M i.val
def bj (M : Mat p k) (j : J M) := r M j.val

lemma split_sum {R : Type} [AddCommMonoid R] (M : Mat p k) (f : Dir M → R) :
    (∑ t, f t) = (∑ j : J M, f j.val) + ∑ i : I M, f i.val :=
  (Fintype.sum_subtype_add_sum_subtype (fun t => Odd (r M t)) f).symm

lemma total_r (M : Mat p k) (hz : M.nz) : (∑ i, ri M i) + ∑ j, bj M j = k := by
  have h := r_sum M hz
  rw [split_sum] at h
  rw [add_comm]
  exact h

lemma evenA (hp : 2 < p) (M : Mat p k) (hk : Odd k) (j : J M) : Even (A M j).len := by
  have h := length hp M j.val
  obtain ⟨n,hn⟩ := hk
  obtain ⟨a,ha⟩ := j.property
  unfold A
  exact ⟨n-a,by omega⟩

lemma oddB (hp : 2 < p) (M : Mat p k) (hk : Odd k) (i : I M) : Odd (B M i).len := by
  apply odd_rest (r M i.val)
  · rw [B,length hp]
    exact hk
  exact Nat.not_odd_iff_even.mp i.property

lemma group_product (hp : 2 < p) (M : Mat p k) (t : Dir M) (g : ZMod p → ℂ) :
    (∏ i, g (proj M t.val i)) = g 0 ^ r M t *
       ∏ a : H p, g (val a) ^ (tab M t).plus a * g (-val a) ^ (tab M t).minus a := by
  let w := fun a => (g a) ^ mult M t a
  have h : (∏ a, w a) = ∏ i, g (proj M t.val i) := by
    simpa [w,mult] using prod_fiberwise' (univ : Finset (Fin k)) (proj M t.val) g
  have he := Fintype.prod_bijective code (code_bij hp) (fun x => w (code x)) w (fun _ => rfl)
  rw [← h,← he,Fintype.prod_option,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  congr 1
  apply prod_congr rfl
  intro a _
  rw [mul_comm]
  rfl
end Two

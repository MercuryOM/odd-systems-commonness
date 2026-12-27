import Sparse
import Full
noncomputable section
namespace Two
open Finset F16
variable {p k d : ℕ} [Fact p.Prime]

lemma complement (hp : 2 < p) (M : Mat p k) (t : Dir M) :
    #{i | proj M t.val i ≠ 0} = (tab M t).len := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun i => proj M t.val i = 0)
  rw [card_univ,Fintype.card_fin] at h
  exact Nat.add_left_cancel (h.trans (length hp M t).symm)

lemma len_pos (hp : 2 < p) (M : Mat p k) (hr : M.rank) (t : Dir M) :
    0 < (tab M t).len := by
  rw [← complement hp M t]
  let x : Nonzero p 1 := ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0)⟩
  have hh : row M (ray t.val x.val) ≠ 0 := mt (row_zero M hr _).mp (ray_ne _ x)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hh
  refine card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,fun h => hi ?_⟩⟩
  rw [ray_row,h,zero_smul]; rfl

lemma singleton_support (hp : 2 < p) (M : Mat p k) (t : Dir M) (h : (tab M t).len = 1) :
    ∃ i, proj M t.val i ≠ 0 ∧ ∀ j, j ≠ i → proj M t.val j = 0 := by
  obtain ⟨i,he⟩ := card_eq_one.mp ((complement hp M t).trans h)
  have aux (j : Fin k) : proj M t.val j ≠ 0 ↔ j = i := by
    simpa using Finset.ext_iff.mp he j
  exact ⟨i,(aux i).mpr rfl,fun j hj => not_not.mp (mt (aux j).mp hj)⟩

lemma proj_sum (M : Mat p k) (t : Option (ZMod p)) (x : Sol M d) :
    ∑ i, proj M t i • x.val i = 0 := by
  have ha : ∑ i, M.a i • x.val i = 0 := congrArg Prod.fst x.property
  have hb : ∑ i, M.b i • x.val i = 0 := congrArg Prod.snd x.property
  cases t with
  | none => exact ha
  | some u =>
    have h (i : Fin k) : proj M (some u) i • x.val i =
        M.b i • x.val i - u • (M.a i • x.val i) := by
      rw [proj,sub_smul,mul_comm,smul_smul]
    simp_rw [h]
    rw [sum_sub_distrib,← smul_sum,ha,hb,smul_zero,sub_zero]

lemma forced_col (hp : 2 < p) (M : Mat p k) (t : Dir M) (h : (tab M t).len = 1) :
    ∃ i, ∀ d, ∀ x : Sol M d, enum M d x i = 0 := by
  obtain ⟨i,hi,hj⟩ := singleton_support hp M t h
  refine ⟨i,fun n x => ?_⟩
  have hh := proj_sum M t.val x
  rw [sum_eq_single i] at hh
  · exact (smul_eq_zero.mp hh).resolve_left hi
  · intro j _ hji; rw [hj j hji,zero_smul]
  · simp

lemma no_single (hp : 2 < p) (M : Mat p k) (hr : M.rank) (hz : M.nz)
    (hk : 5 ≤ k) (hlen : ∀ t : Dir M, (tab M t).len ≠ 1) : NoSingle M := by
  intro i a b h
  let u : U p 1 := (fun _ => a,fun _ => b)
  suffices u = 0 from ⟨congrFun (congrArg Prod.fst this) 0,congrFun (congrArg Prod.snd this) 0⟩
  by_contra hu
  have he (j : Fin k) (hj : j ≠ i) : row M u j = 0 := funext fun _ => h j hj
  have pos : 0 < (univ.erase i).card := by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega
  obtain ⟨j,hj⟩ := card_pos.mp pos
  obtain ⟨t,ht⟩ := (ray_iff M hz u).mp ⟨hu,j,he j (mem_erase.mp hj).1⟩
  have sub : univ.filter (fun l => proj M t.1.val l ≠ 0) ⊆ {i} := by
    intro l hl
    rw [mem_singleton]
    by_contra hli
    have h0 := he l hli
    rw [← ht,ray_row] at h0
    exact (smul_ne_zero (mem_filter.mp hl).2 t.2.property) h0
  have size := card_le_card sub
  rw [card_singleton,complement hp M] at size
  exact hlen t.1 (le_antisymm size (len_pos hp M hr _))

lemma large_sol (hp : 2 < p) (M : Mat p k) (hr : M.rank) (hk : 5 ≤ k) :
    (2:ℝ)^k < 2 * Fintype.card (Sol M 2) := by
  let n := Fintype.card (V p 2)
  have he : n^2 * Fintype.card (Sol M 2) = n^k := by exact_mod_cast card_eq M hr 2
  have hn : 4 ≤ n := by simp [n]; nlinarith
  have hx : n^2 * 2^k < n^k := by
    obtain ⟨z,hz⟩ : ∃ z, k = z+3 := ⟨k-3,by omega⟩
    have hzz : 3 < z+3 := by omega
    have h1 : 2^(z+3) < n^(z+1) := by
      have h2 : 2^(z+3) < 2^(2*(z+1)) := pow_lt_pow_right₀ (by norm_num) (by omega)
      rw [pow_mul] at h2
      exact h2.trans_le (Nat.pow_le_pow_left hn _)
    calc
      _ < n^2 * n^(z+1) := Nat.mul_lt_mul_of_pos_left (hz ▸ h1) (by positivity)
      _ = _ := by rw [← pow_add,show 2+(z+1)=k by omega]
  have h : 2^k < Fintype.card (Sol M 2) := Nat.lt_of_mul_lt_mul_left (hx.trans_eq he.symm)
  exact_mod_cast (show 2^k < 2 * Fintype.card (Sol M 2) by omega)

theorem singleton_bad (hp : 2 < p) (M : Mat p k) (hr : M.rank) (hk : 5 ≤ k)
    (t : Dir M) (h : (tab M t).len = 1) : ¬ RandomBound (enum M 2) := by
  obtain ⟨i,hf⟩ := forced_col hp M t h
  let z : Sol M 2 := ⟨0,by simp [res]⟩
  rw [← common_iff_random]
  apply forced_zero _ 0 z i (hf 2) _ (large_sol hp M hr hk)
  exact fun x => ⟨fun hx => Subtype.ext (funext hx),by rintro rfl; intro j; rfl⟩
end Two

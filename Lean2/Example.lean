import Criterion
import Mathlib.Tactic.FinCases
noncomputable section
namespace F16.Eleven
open Finset
variable {H : Type} [Group H] [DecidableEq H] [Fintype H]

def row (t : H) (x y : ℕ) (a : H) := (if a = 1 then x else 0) + (if a = t then y else 0)
def pairRow (t : H) (x y : ℕ) : Table H := ⟨row t x y,row t x y⟩
def source (t : H) (i : Fin 3) : Table H :=
  if i = 0 then pairRow t 2 2 else if i = 1 then pairRow t 4 1 else pairRow t 2 3
def target (t : H) : Table H := ⟨row t 4 0,row t 0 1⟩
def cost (t a : H) : ℝ := if a = 1 then 0 else if a = t then 1 else 10

lemma row_size (t : H) (x y : ℕ) : size (row t x y) = (x:ℝ)+y := by
  simp [size,row,sum_add_distrib,apply_ite Nat.cast]
lemma row_price (t : H) (x y : ℕ) (d : H → ℝ) :
    price d (row t x y) = d 1 * x + d t * y := by
  simp [price,row,mul_add,sum_add_distrib,apply_ite Nat.cast]
omit [Fintype H] in
lemma pair_count (t : H) (x y : ℕ) : (pairRow t x y).count = row t (x+x) (y+y) := by
  ext a
  simp only [Table.count,pairRow,row]
  split_ifs <;> omega
omit [Fintype H] in
lemma target_count (t : H) : (target t).count = row t 4 1 := by
  ext a
  simp [Table.count,target,row]

lemma shift_price (t : H) (s : Fin 3 × H) : price (cost t) (translated (source t) s) =
    price (fun a => cost t (s.2⁻¹ * a)) (source t s.1).count := by
  apply Fintype.sum_equiv (Equiv.mulLeft s.2)
  intro a
  simp [translated]

theorem joint_impossible (t : H) (ht : t ≠ 1) (h2 : t*t ≠ 1) :
    ¬ Pass (translated (source t)) (target t).count := by
  apply dual_blocks (d := cost t) (l := 1)
  · intro a
    unfold cost
    split_ifs <;> norm_num
  · norm_num
  rintro ⟨i,s⟩
  rw [size_translated,shift_price,target_count,row_size,row_price]
  have hc : cost t 1 = 0 := by simp [cost]
  have hc' : cost t t = 1 := by simp [cost,ht]
  have hn : 0 ≤ cost t (s⁻¹ * t) := by unfold cost; split_ifs <;> norm_num
  have h : (cost t s⁻¹ = 0 ∧ cost t (s⁻¹ * t) = 1) ∨
      (cost t s⁻¹ = 1 ∧ cost t (s⁻¹ * t) = 10) ∨ cost t s⁻¹ = 10 := by
    by_cases a : s⁻¹ = 1
    · left; simp [a,hc,hc']
    by_cases b : s⁻¹ = t
    · right; left
      have ne : t*t ≠ t := by simpa using ht
      simp [b,cost,h2,ne,ht]
    right; right; simp [cost,a,b]
  fin_cases i <;> norm_num [source,pair_count,row_size,row_price,hc,hc'] <;>
    rcases h with ⟨h,h'⟩|⟨h,h'⟩|h <;> linarith

theorem separate_tests (t : H) :
    (∃ s, ∀ a, translated (source t) s a ≤ 2 * (target t).count a) ∧
    (∃ s, size (translated (source t) s) ≤ 2 * size (target t).count - 2) := by
  refine ⟨⟨(1,1),fun a => ?_⟩,⟨(0,1),?_⟩⟩
  · norm_num [translated,source,pair_count,target_count,row]
    split_ifs <;> omega
  · rw [size_translated]
    norm_num [source,pair_count,target_count,row_size]
theorem negative (t : H) (ht : t ≠ 1) (h2 : t*t ≠ 1) :
    ¬ SpectralSafe 11 (fun _ : Unit => 6) (fun j => if j = 0 then 3 else 1)
      (source t) (fun _ => target t) := by
  intro safe
  have sz : size (target t).count = 5 := by rw [target_count,row_size]; norm_num
  have len : (target t).len = 5 := by
    unfold size at sz
    unfold Table.len
    exact_mod_cast sz
  apply joint_impossible t ht h2
  apply spectral_necessary 11 (fun _ : Unit => 6) (fun j => if j = 0 then 3 else 1)
    (source t) (fun _ => target t) _ _ _ safe ()
  · intro i; rw [len]; exact ⟨2,rfl⟩
  · intro i; norm_num
  · intro i; rw [sz]; norm_num
end F16.Eleven

namespace F16.Nine
open Finset
variable {H : Type} [Group H] [DecidableEq H] [Fintype H]
def source (u : ℕ) (_ : Unit) : Table H :=
  let f := fun a : H => if a = 1 then u+1 else 0
  ⟨f,f⟩

omit [Fintype H] in
lemma move (u : ℕ) (s : Unit × H) (a : H) :
    translated (source u) s a = if s.2 = a⁻¹ then 2*(u+1) else 0 := by
  simp [translated,Table.count,source,mul_eq_one_iff_eq_inv,two_mul]
  split <;> simp

theorem mix (u : ℕ) (B : H → ℕ) (hlen : (u:ℝ) + 2 ≤ size B) :
    Pass (translated (source u)) B := by
  let w := fun s : Unit × H => (B s.2⁻¹ : ℝ) / size B
  have hp : 0 < size B := by linarith [Nat.cast_nonneg (α := ℝ) u]
  have ht : ∑ s, w s = 1 := by
    simp only [w,Fintype.sum_prod_type,Fintype.sum_unique,← sum_div]
    have he : ∑ a, (B a⁻¹:ℝ) = size B := Fintype.sum_equiv (Equiv.inv H) _ _ (fun _ => rfl)
    rw [he,div_self hp.ne']
  refine ⟨w,fun s => div_nonneg (by positivity) hp.le,ht,fun a => ?_,?_⟩
  · simp only [w,Fintype.sum_prod_type,Fintype.sum_unique,move,Nat.cast_ite,Nat.cast_zero,
      mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,inv_inv]
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left hlen (Nat.cast_nonneg (α := ℝ) (B a)),
      Nat.cast_nonneg (α := ℝ) (B a)]
  · have hsize (s : Unit × H) : size (translated (source u) s) = 2*((u:ℝ)+1) := by
      rw [size_translated]
      simp [size,source,Table.count,sum_add_distrib,two_mul]
    simp_rw [hsize]
    rw [← sum_mul,ht]
    linarith

omit [Fintype H] in
theorem single_fails (u : ℕ) (B : H → ℕ) (cap : ∀ a, B a ≤ u) (s : Unit × H) :
    ∃ a, 2*B a < translated (source u) s a := by
  refine ⟨s.2⁻¹,?_⟩
  rw [move,inv_inv,ite_eq_left rfl]
  have := cap s.2⁻¹
  omega
end F16.Nine

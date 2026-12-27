import Separation
noncomputable section
namespace F16
open Finset
variable {S H : Type*} [Fintype S] [Fintype H]
def price (d : H → ℝ) (B : H → ℕ) := ∑ a, d a * B a

def Dual (A : S → H → ℕ) (B : H → ℕ) (d : H → ℝ) (l : ℝ) :=
  ∀ s, l * (2 * size B - 2) + 2 * price d B < l * size (A s) + price d (A s)

variable {A : S → H → ℕ} {B : H → ℕ} {d : H → ℝ} {l : ℝ}
lemma dual_blocks (hd : ∀ a, 0 ≤ d a) (hl : 0 ≤ l) (sep : Dual A B d l) : ¬ Pass A B := by
  rintro ⟨w,p⟩
  have pos : ∃ i, 0 < w i := by
    by_contra! h
    have : ∑ i, w i ≤ 0 := sum_nonpos fun i _ => h i
    linarith [p.total]
  obtain ⟨i,hi⟩ := pos
  let c := l * (2 * size B - 2) + 2 * price d B
  have h : (∑ s, w s * c) < ∑ s, w s * (l * size (A s) + price d (A s)) :=
    sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (sep s).le (p.nn s))
      ⟨i,mem_univ _, mul_lt_mul_of_pos_left (sep _) hi⟩
  have hc : ∑ s, w s * price d (A s) ≤ 2 * price d B := by
    unfold price
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro a _
    calc
      _ = d a * (∑ s, w s * A s a) := by rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ ≤ d a * (2 * B a) := mul_le_mul_of_nonneg_left (p.cap a) (hd a)
      _ = _ := by ring
  rw [← sum_mul,p.total,one_mul] at h
  simp only [mul_add, sum_add_distrib, mul_left_comm (w _) l, ← mul_sum] at h
  exact (not_lt_of_ge (add_le_add (mul_le_mul_of_nonneg_left p.deg hl) hc)) h

theorem fail_iff_dual : ¬ Pass A B ↔
    ∃ d : H → ℝ, ∃ l : ℝ, (∀ a, 0 < d a) ∧ 0 < l ∧ Dual A B d l := by
  constructor
  · intro hp
    let v := fun s : S => fun a : Option H => Option.elim a (size (A s)) (fun b => (A s b : ℝ))
    let x := fun a : Option H => Option.elim a (2 * size B - 2) (fun b => 2 * (B b : ℝ))
    have h : ¬ Mixture v x := by
      rintro ⟨w,hn,ht,hc⟩
      exact hp ⟨w,hn,ht,fun a => hc (some a),hc none⟩
    obtain ⟨f,hf,hs⟩ := positive_separate h
    refine ⟨fun a => f (some a),f none,fun _ => hf _,hf _,fun s => ?_⟩
    specialize hs s
    rw [Fintype.sum_option,Fintype.sum_option] at hs
    simpa [price,x,v,mul_left_comm (f (some _)) (2:ℝ),← mul_sum] using hs
  · rintro ⟨d,l,hd,hl,h⟩
    exact dual_blocks (fun a => (hd a).le) hl.le h

theorem exponent_gap (h : ¬ Pass A B) (len : 3 ≤ size B) :
    ∃ v : H → ℝ, ∃ l : ℝ, 0 < l ∧ (∀ a, l < v a) ∧ 2*l < price v B ∧
      ∀ s, 2 * price v B - 2*l < price v (A s) := by
  obtain ⟨d,l,hd,hl,sep⟩ := fail_iff_dual.mp h
  let v := fun a => d a + l
  have he (C : H → ℕ) : price v C = price d C + l * size C := by
    simp [price,v,size,add_mul,sum_add_distrib,mul_sum]
  refine ⟨v,l,hl,fun a => lt_add_of_pos_left l (hd a),?_,fun s => ?_⟩
  · have nn : 0 ≤ price d B := sum_nonneg fun a _ => mul_nonneg (hd a).le (by positivity)
    rw [he]
    nlinarith
  · rw [he,he]
    linarith [sep s]
end F16

module

public import Std

@[expose] public section

section -- Model

namespace Dice

inductive Face where
  | A | B | C
  deriving DecidableEq, Repr
open Face

abbrev Word := List Face

/-- Faces are read from smallest to largest. -/
def wins (x y : Face) : Word → Nat
  | [] => 0
  | h :: t => (if h = y then t.count x else 0) + wins x y t

def Realizes (n w : Nat) (s : Word) : Prop :=
  s.count A = n ∧ s.count B = n ∧ s.count C = n ∧
  wins A B s = w ∧ wins B C s = w ∧ wins C A s = w

def Attain (n w : Nat) : Prop := ∃ s, Realizes n w s

def Spectrum (n w : Nat) : Prop := n * n < 2 * w ∧ Attain n w

end Dice
end

section -- Slots
namespace Dice

abbrev Vec := List Nat
def Box (n : Nat) (x : Vec) : Prop := ∀ a ∈ x, a ≤ n

def lo (z : Vec) (a : Nat) : Nat := z.countP (fun b => decide (a < b))
def hi (z : Vec) (a : Nat) : Nat := z.countP (fun b => decide (a ≤ b))

def lower (x z : Vec) : Nat := (x.map (lo z)).sum
def upper (x z : Vec) : Nat := (x.map (hi z)).sum

def Feasible (n w : Nat) : Prop :=
  ∃ x z : Vec, x.length = n ∧ z.length = n ∧ Box n x ∧ Box n z ∧
    w ≤ x.sum ∧ w + z.sum ≤ n*n ∧ w ≤ upper x z

end Dice
end

section -- Transfer

namespace Dice
namespace Transfer

def gap : Vec → Vec → Nat
  | a :: x, b :: y => b - a + gap x y
  | _, _ => 0

theorem boxCons {a n : Nat} {x : Vec} : Box n (a :: x) ↔ a ≤ n ∧ Box n x := by
  simp [Box]

theorem gap_balance {x y : Vec} (l : x.length = y.length) :
    x.sum + gap x y = y.sum + gap y x := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [gap]
  | cons a x ih =>
    cases y with
    | nil => simp at l
    | cons b y =>
      have h := ih (y := y) (by simpa using l)
      simp only [List.sum_cons, gap]
      omega

theorem hi_down {a b : Nat} (h : a ≤ b) (z : Vec) : hi z b ≤ hi z a := by
  unfold hi
  induction z with
  | nil => exact .refl
  | cons c z ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    split <;> split <;> omega

theorem lo_down {a b : Nat} (h : a ≤ b) (z : Vec) : lo z b ≤ lo z a :=
  hi_down (Nat.succ_le_succ h) z

theorem lo_hi (a : Nat) (z : Vec) : lo z a ≤ hi z a :=
  hi_down (Nat.le_succ a) z

theorem lower_upper (x z : Vec) : lower x z ≤ upper x z := by
  induction x with
  | nil => exact .refl
  | cons a x ih => exact Nat.add_le_add (lo_hi a z) ih

theorem raise_one {n : Nat} {x y : Vec} (l : x.length = y.length)
    (bx : Box n x) (by' : Box n y) (h : 0 < gap x y) :
    ∃ r : Vec, r.length = x.length ∧ Box n r ∧ r.sum = x.sum + 1 ∧
      gap r y + 1 = gap x y ∧ (∀ z, lower x z ≤ upper r z) ∧
      (∀ a, hi x a ≤ hi r a) := by
  induction x generalizing y with
  | nil => cases y <;> simp [gap] at h
  | cons a x ih =>
    cases y with
    | nil => simp at l
    | cons b y =>
      rw [boxCons] at bx by'
      by_cases ab : a < b
      · refine ⟨(a+1)::x, rfl, boxCons.mpr ⟨by omega, bx.2⟩, ?_, ?_, ?_, ?_⟩
        · simp only [List.sum_cons]; omega
        · simp only [gap]; omega
        · intro z
          exact Nat.add_le_add (Nat.le_refl (lo z a)) (lower_upper x z)
        · intro c
          simp only [hi, List.countP_cons, decide_eq_true_eq]
          split <;> split <;> omega
      · obtain ⟨r,lr,br,sr,gr,ur,mr⟩ := ih (y := y) (by simpa using l) bx.2 by'.2
          (by simp only [gap] at h; omega)
        refine ⟨a::r, by simp [lr], boxCons.mpr ⟨bx.1,br⟩, ?_, ?_, ?_, ?_⟩
        · simp only [List.sum_cons]; omega
        · simp only [gap]; omega
        · intro z
          exact Nat.add_le_add (lo_hi a z) (ur z)
        · intro c
          simp only [hi, List.countP_cons]
          exact Nat.add_le_add (mr c) (.refl)

theorem drop_one {n : Nat} {x y : Vec} (l : x.length = y.length)
    (bx : Box n x) (h : 0 < gap y x) :
    ∃ r : Vec, r.length = x.length ∧ Box n r ∧ r.sum + 1 = x.sum ∧
      gap r y = gap x y ∧ (∀ z, upper x z ≤ upper r z) := by
  induction x generalizing y with
  | nil => cases y <;> simp [gap] at h
  | cons a x ih =>
    cases y with
    | nil => simp at l
    | cons b y =>
      rw [boxCons] at bx
      by_cases ba : b < a
      · refine ⟨(a-1)::x, rfl, boxCons.mpr ⟨by omega, bx.2⟩, ?_, ?_, ?_⟩
        · simp only [List.sum_cons]; omega
        · simp only [gap]; omega
        · intro z
          exact Nat.add_le_add (hi_down (Nat.sub_le a 1) z) (.refl)
      · obtain ⟨r,lr,br,sr,gr,ur⟩ := ih (y := y) (by simpa using l) bx.2
          (by simp only [gap] at h; omega)
        refine ⟨a::r, by simp [lr], boxCons.mpr ⟨bx.1,br⟩, ?_, ?_, ?_⟩
        · simp only [List.sum_cons]; omega
        · simp only [gap]; omega
        · intro z
          exact Nat.add_le_add (Nat.le_refl (hi z a)) (ur z)


theorem gap_zero {x y : Vec} (len : x.length = y.length) (g : gap x y = 0)
    (z : Vec) : lower x z ≤ lower y z := by
  induction x generalizing y with
  | nil => cases y <;> first | exact .refl | simp at len
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      simp only [gap] at g
      exact Nat.add_le_add (lo_down (a := b) (b := a) (by omega) z)
        (ih (y := y) (by simpa using len) (by omega))

theorem cross {n t : Nat} {x y z : Vec} (len : x.length = y.length)
    (bx : Box n x) (by' : Box n y) (s : y.sum ≤ x.sum)
    (u : t ≤ upper x z) (l : lower y z ≤ t) :
    ∃ r : Vec, r.length = x.length ∧ Box n r ∧ r.sum = x.sum ∧
      lower r z ≤ t ∧ t ≤ upper r z := by
  by_cases done : lower x z ≤ t
  · exact ⟨x, rfl, bx, rfl, done, u⟩
  have pos : 0 < gap x y := Nat.pos_of_ne_zero fun h =>
    done (Nat.le_trans (gap_zero len h z) l)
  obtain ⟨p,lp,bp,sp,gp,up,_⟩ := raise_one len bx by' pos
  have lpy := lp.trans len
  obtain ⟨r,lr,br,sr,gr,ur⟩ := drop_one lpy bp (by have := gap_balance lpy; omega)
  have step : t ≤ upper r z := Nat.le_trans (Nat.le_trans (by omega : t ≤ lower x z) (up z)) (ur z)
  obtain ⟨v,lv,bv,sv,low,high⟩ := cross (lr.trans lpy) br by' (by omega) step l
  exact ⟨v, lv.trans (lr.trans lp), bv, by omega, low, high⟩
termination_by gap x y
decreasing_by omega

theorem lower_sum {n s : Nat} {x : Vec} (bx : Box n x) (le : s ≤ x.sum) :
    ∃ r : Vec, r.length = x.length ∧ Box n r ∧ r.sum = s ∧
      ∀ z, upper x z ≤ upper r z := by
  by_cases eq : s = x.sum
  · exact ⟨x, rfl, bx, eq.symm, fun _ => .refl⟩
  have len : x.length = (List.replicate x.length 0).length := by simp
  have bal := gap_balance len
  rw [List.sum_replicate_nat, Nat.mul_zero] at bal
  obtain ⟨p,lp,bp,sp,_,up⟩ := drop_one len bx (by omega)
  obtain ⟨r,lr,br,sr,ur⟩ := lower_sum bp (s := s) (by omega)
  exact ⟨r,lr.trans lp,br,sr,fun z => Nat.le_trans (up z) (ur z)⟩
termination_by x.sum
decreasing_by omega

theorem mono_second {p z : Vec} (h : ∀ a, hi z a ≤ hi p a) (x : Vec) :
    upper x z ≤ upper x p := by
  induction x with
  | nil => exact .refl
  | cons a x ih => exact Nat.add_le_add (h a) ih

theorem raise_sum {n t : Nat} {z : Vec} (bz : Box n z) (le : z.sum ≤ t)
    (bd : t ≤ z.length*n) :
    ∃ r : Vec, r.length = z.length ∧ Box n r ∧ r.sum = t ∧
      ∀ x, upper x z ≤ upper x r := by
  by_cases eq : t = z.sum
  · exact ⟨z, rfl, bz, eq.symm, fun _ => .refl⟩
  have len : z.length = (List.replicate z.length n).length := by simp
  have bal := gap_balance len
  rw [List.sum_replicate_nat] at bal
  have box : Box n (List.replicate z.length n) := by
    intro a ha
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha
    exact .refl
  obtain ⟨p,lp,bp,sp,_,_,mp⟩ := raise_one len bz box (by omega)
  obtain ⟨r,lr,br,sr,ur⟩ := raise_sum bp (t := t) (by omega) (by rw [lp]; exact bd)
  exact ⟨r,lr.trans lp,br,sr,fun x => Nat.le_trans (mono_second mp x) (ur x)⟩
termination_by t - z.sum
decreasing_by omega

end Transfer
end Dice
end

section -- Extract

namespace Dice

open Face

theorem box_lift {m : Nat} {x : Vec} (h : Box m x) :
    Box (m+1) (x.map Nat.succ) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact Nat.succ_le_succ (h b hb)

theorem sum_lift (x : Vec) : (x.map Nat.succ).sum = x.sum + x.length := by
  induction x with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

theorem lower_lift (x z : Vec) :
    lower (x.map Nat.succ) (z.map Nat.succ) = lower x z := by
  unfold lower
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp [lo, List.countP_map, Function.comp_def]

theorem upper_lift (x z : Vec) :
    upper (x.map Nat.succ) (z.map Nat.succ) = upper x z := by
  unfold upper
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp [hi, List.countP_map, Function.comp_def]

theorem lower_zero (x z : Vec) : lower x (0 :: z) = lower x z := by
  unfold lower
  congr 1

theorem upper_zero (x z : Vec) : upper x z ≤ upper x (0 :: z) := by
  unfold upper
  induction x with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    simp [hi, List.countP_cons]

/-- Extract the B-slot indices of the A and C faces. The C-over-A count
is squeezed between the strict and the weak comparison counts. -/
theorem extract_slots (s : Word) :
    ∃ x z : Vec, x.length = s.count A ∧ z.length = s.count C ∧
      Box (s.count B) x ∧ Box (s.count B) z ∧
      x.sum = wins A B s ∧ wins B C s + z.sum = s.count B * s.count C ∧
      lower x z ≤ wins C A s ∧ wins C A s ≤ upper x z := by
  induction s with
  | nil => exact ⟨[], [], rfl, rfl, by simp [Box], by simp [Box], rfl, rfl, .refl, .refl⟩
  | cons d t ih =>
    obtain ⟨x,z,lx,lz,bx,bz,sx,sz,l,u⟩ := ih
    cases d with
    | A =>
      refine ⟨0 :: x,z,?_⟩
      have hl : lo z 0 ≤ z.length := List.countP_le_length
      have hu : hi z 0 = z.length := by simp [hi]
      have h0 : Box (t.count B) (0 :: x) := by simp [Box]; exact bx
      simp [wins, lx, lz, h0, bz, sx, sz, lower, upper, hu]
      unfold lower at l
      unfold upper at u
      omega
    | B =>
      refine ⟨x.map Nat.succ,z.map Nat.succ,?_⟩
      simp [wins, lx, lz, box_lift bx, box_lift bz, sum_lift,
        sx, Nat.succ_mul, lower_lift, upper_lift, l, u]
      omega
    | C =>
      refine ⟨x,0 :: z,?_⟩
      have h0 : Box (t.count B) (0 :: z) := by simp [Box]; exact bz
      have u' := Nat.le_trans u (upper_zero x z)
      simp [wins, lx, lz, h0, bx, sx, Nat.mul_succ,
        lower_zero, l, u']
      omega

theorem spectrum_three : Spectrum 3 5 := by
  refine ⟨by decide, [A,C,B,B,A,C,C,B,A], ?_⟩
  unfold Realizes
  decide

theorem spectrum_four : Spectrum 4 9 := by
  refine ⟨by decide, [A,B,A,C,C,C,B,B,B,A,C,A], ?_⟩
  unfold Realizes
  decide

theorem spectrum_six : Spectrum 6 21 := by
  refine ⟨by decide, [A,A,C,C,C,B,B,B,A,C,B,B,B,A,A,A,C,C], ?_⟩
  unfold Realizes
  decide

theorem length_two {x : Vec} (h : x.length = 2) : ∃ a b : Nat, x = [a,b] := by
  cases x with
  | nil => contradiction
  | cons a t =>
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj h)
    exact ⟨a,b,rfl⟩

theorem spectrum_small_empty {n w : Nat} (h : n ≤ 2) : ¬ Spectrum n w := by
  rintro ⟨less,s,la,lb,lc,ab,bc,ca⟩
  obtain ⟨x,z,lx,lz,bx,_,sx,sz,_,u⟩ := extract_slots s
  rw [la] at lx
  rw [lc] at lz
  rw [lb] at bx
  rw [ab] at sx
  rw [bc,lb,lc] at sz
  rw [ca] at u
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl
  · omega
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp lx
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp lz
    simp [upper,hi,List.countP_cons] at sx sz u
    split at u <;> omega
  · obtain ⟨a,b,rfl⟩ := length_two lx
    obtain ⟨c,d,rfl⟩ := length_two lz
    simp [Box] at bx
    simp [upper,hi,List.countP_cons] at sx sz u
    repeat first | omega | split at u

theorem wins_cat (x y : Face) (s t : Word) :
    wins x y (s ++ t) = wins x y s + s.count y * t.count x + wins x y t := by
  induction s with
  | nil => simp [wins]
  | cons d s ih =>
    simp only [List.cons_append, wins, List.count_cons, List.count_append, ih, beq_iff_eq]
    by_cases h : d = y
    · simp only [ite_eq_left h, Nat.succ_mul]; omega
    · simp only [ite_eq_right h, Nat.add_zero]; omega

/-- Append a fair pair of extra faces on each die. -/
theorem spectrum_add_two {n w : Nat} (h : Spectrum n w) :
    Spectrum (n + 2) (w + 2*n + 2) := by
  obtain ⟨less,s,la,lb,lc,ab,bc,ca⟩ := h
  refine ⟨?_,s ++ [A,B,C,C,B,A],?_⟩
  · simp only [Nat.mul_add, Nat.add_mul]
    omega
  · simp [Realizes, wins_cat, wins, la, lb, lc, ab, bc, ca]
    omega

theorem spectrum_nonempty {n : Nat} (h : 3 ≤ n) : ∃ w, Spectrum n w := by
  obtain ⟨k,rfl⟩ := Nat.le.dest h
  suffices (∃ w, Spectrum (3+k) w) ∧ (∃ w, Spectrum (3+k+1) w) from this.1
  induction k with
  | zero => exact ⟨⟨5,spectrum_three⟩,⟨9,spectrum_four⟩⟩
  | succ k ih =>
    obtain ⟨⟨w,hw⟩,other⟩ := ih (by omega)
    exact ⟨other,⟨_,spectrum_add_two hw⟩⟩

theorem row_complement (a : Nat) (x z : Vec) :
    lo z a + upper z (a :: x) = z.length + upper z x := by
  induction z with
  | nil => rfl
  | cons b z ih =>
    simp only [lo, upper, hi, List.map_cons, List.sum_cons, List.length_cons,
      List.countP_cons, decide_eq_true_eq] at ih ⊢
    by_cases h : a < b
    · simp only [h, Nat.not_le_of_lt h, ite_true, ite_false]; omega
    · simp only [h, Nat.le_of_not_lt h, ite_true, ite_false]; omega

theorem complement (x z : Vec) : lower x z + upper z x = x.length * z.length := by
  induction x with
  | nil =>
    have h : hi [] = fun _ => 0 := by funext a; rfl
    simp [lower, upper, h, List.map_const']
  | cons a x ih =>
    rw [show lower (a :: x) z = lo z a + lower x z from List.sum_cons,
      List.length_cons, Nat.succ_mul]
    have h := row_complement a x z
    omega

theorem diagonal_bound (x : Vec) : 2 * lower x x ≤ x.length * x.length := by
  suffices ∀ y, lower y x ≤ upper y x by
    have h := this x
    have h' := complement x x
    omega
  intro y
  induction y with
  | nil => exact Nat.le_refl _
  | cons a y ih =>
    simp only [lower,upper,List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    apply List.countP_mono_left
    intro b _ h
    exact decide_eq_true (Nat.le_of_lt (of_decide_eq_true h))

end Dice
end

section -- Construct

namespace Dice
open Face

namespace Construct

/-- For every occurrence of d, count the B faces strictly to its left. -/
def positions (d : Face) : Word → Vec
  | [] => []
  | f :: s =>
    if f = B then (positions d s).map Nat.succ
    else if f = d then 0 :: positions d s
    else positions d s

theorem positions_length (s : Word) {d : Face} (h : d ≠ B) :
    (positions d s).length = s.count d := by
  induction s with
  | nil => simp [positions]
  | cons f s ih =>
    by_cases hb : f = B
    · subst f
      simp [positions, ih, Ne.symm h]
    · by_cases hd : f = d <;> simp [positions, ih, hb, hd, h]

theorem perm_sum {x y : Vec} (p : x.Perm y) : x.sum = y.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem sum_succ (v : Vec) :
    (v.map Nat.succ).sum = v.sum + v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

theorem positions_scores (s : Word) {d : Face} (h : d ≠ B) :
    wins d B s = (positions d s).sum ∧
    wins B d s + (positions d s).sum = s.count B * s.count d := by
  induction s with
  | nil => simp [positions, wins]
  | cons f s ih =>
    by_cases hb : f = B
    · subst f
      simp only [positions, wins, ite_true, ite_eq_right (Ne.symm h),
        List.count_cons_self, List.count_cons_of_ne (Ne.symm h), Nat.add_mul, Nat.one_mul,
        sum_succ, positions_length s h]
      omega
    · by_cases hd : f = d
      · subst f
        simp only [positions, wins, ite_eq_right h, ite_true, List.count_cons_self,
          List.count_cons_of_ne h, List.sum_cons, Nat.mul_add, Nat.mul_one]
        omega
      · simp [positions, wins, hb, hd, ih.1, ih.2]

theorem insert_same {d : Face} (h : d ≠ B) (p q : Word) :
    (positions d (p ++ d :: q)).Perm (p.count B :: positions d (p ++ q)) := by
  induction p with
  | nil => simp [positions, h]
  | cons f p ih =>
    by_cases hb : f = B
    · subst f
      simpa [positions] using ih.map Nat.succ
    · by_cases hd : f = d
      · simp only [List.cons_append, positions, ite_eq_right hb, ite_eq_left hd,
          List.count_cons_of_ne hb]
        exact (ih.cons 0).trans (List.Perm.swap _ _ _)
      · simpa [positions, hb, hd, List.count_cons] using ih

theorem insert_other {d e : Face} (hb : e ≠ B) (hd : e ≠ d) (p q : Word) :
    positions d (p ++ e :: q) = positions d (p ++ q) := by
  induction p with
  | nil => simp [positions, hb, hd]
  | cons f p ih => simp [positions, ih]

theorem cut {s : Word} {a k : Nat} (ha : a ≤ s.count B)
    (hl : lo (positions C s) a ≤ k) (hu : k ≤ hi (positions C s) a) :
    ∃ p q : Word, s = p ++ q ∧ p.count B = a ∧ q.count C = k := by
  induction s generalizing a with
  | nil =>
    simp [hi, lo, positions] at ha hl hu
    exact ⟨[], [], rfl, ha.symm, hu.symm⟩
  | cons f s ih =>
    have step (r : Nat) (hr : r + (if f = B then 1 else 0) = a)
        (h : r ≤ s.count B) (l : lo (positions C s) r ≤ k)
        (u : k ≤ hi (positions C s) r) :
        ∃ p q : Word, f :: s = p ++ q ∧ p.count B = a ∧ q.count C = k := by
      obtain ⟨p,q,e,b,c⟩ := ih h l u
      exact ⟨f :: p, q, by simp [e], by simp [List.count_cons, b, hr], c⟩
    cases f with
    | A => exact step a rfl (by simpa using ha) hl hu
    | B =>
      cases a with
      | zero =>
        simp [positions, lo, hi, List.countP_map, Function.comp_def,
          positions_length s (show C ≠ B by decide)] at hl hu
        exact ⟨[], B :: s, rfl, rfl, by simp; omega⟩
      | succ a =>
        apply step a rfl (by simpa using ha)
        · simpa [lo, positions, List.countP_map, Function.comp_def] using hl
        · simpa [hi, positions, List.countP_map, Function.comp_def] using hu
    | C =>
      simp [positions, lo, hi, List.countP_cons] at hl hu
      by_cases h : k ≤ hi (positions C s) a
      · exact step a rfl (by simpa using ha) hl h
      · have hz : a = 0 := by
          unfold hi at h
          split at hu <;> omega
        subst a
        simp [hi, positions_length s (show C ≠ B by decide)] at h hu
        exact ⟨[], C :: s, rfl, rfl, by simp; omega⟩

theorem row_bounds (z : Vec) (a : Nat) : lo z a ≤ hi z a := by
  apply List.countP_mono_left
  intro b _ h
  exact decide_eq_true (Nat.le_of_lt (of_decide_eq_true h))

theorem bounds (x z : Vec) : lower x z ≤ upper x z := by
  induction x with
  | nil => exact Nat.le_refl 0
  | cons a x ih => exact Nat.add_le_add (row_bounds z a) ih

/-- Start with B faces and insert the prescribed C faces. -/
theorem seed {n : Nat} {z : Vec} (bz : Box n z) :
    ∃ s : Word, s.count B = n ∧ (positions C s).Perm z ∧
      (positions A s).Perm [] ∧ wins C A s = 0 := by
  induction z with
  | nil =>
    refine ⟨List.replicate n B, by simp, ?_⟩
    clear bz
    induction n with
    | zero => simp [positions, wins]
    | succ n ih =>
      simp [List.replicate_succ, positions, wins] at ih ⊢
      exact ih
  | cons b z ih =>
    obtain ⟨s, hB, hz, hx, hs⟩ := ih (fun a ha => bz a (by simp [ha]))
    have hb : b ≤ s.count B := by rw [hB]; exact bz b (by simp)
    obtain ⟨p, q, rfl, hp, _⟩ := cut hb (Nat.le_refl _) (row_bounds _ b)
    refine ⟨p ++ C :: q, by simpa using hB, ?_, ?_, ?_⟩
    · have ins := insert_same (show C ≠ B by decide) p q
      rw [hp] at ins
      exact ins.trans (hz.cons b)
    · rw [insert_other (show C ≠ B by decide) (show C ≠ A by decide)]
      exact hx
    · have h : (p ++ C :: q).count A = 0 := by
        have hc := hx.length_eq
        rw [positions_length _ (show A ≠ B by decide)] at hc
        simpa using hc
      generalize p ++ C :: q = t at h ⊢
      clear hs hx hz
      induction t with
      | nil => rfl
      | cons f t ih =>
        have hf : f ≠ A := by intro e; simp [e] at h
        simp [wins, hf, ih (by simpa [hf] using h)]

theorem add_wins (p q : Word) :
    wins C A (p ++ A :: q) = wins C A (p ++ q) + q.count C := by
  induction p with
  | nil => simp [wins, Nat.add_comm]
  | cons f p ih => simp [wins, ih, Nat.add_assoc]

/-- Each A can be placed in its prescribed gap independently of the other A
faces. The cut selects how many C faces remain above it. -/
theorem at_slots {n t : Nat} {x z : Vec}
    (bx : Box n x) (bz : Box n z) (low : lower x z ≤ t) (high : t ≤ upper x z) :
    ∃ s : Word, s.count B = n ∧ (positions C s).Perm z ∧
      (positions A s).Perm x ∧ wins C A s = t := by
  induction x generalizing t with
  | nil =>
    have e : t = 0 := Nat.eq_zero_of_le_zero high
    subst t
    exact seed bz
  | cons a x ih =>
    change lo z a + lower x z ≤ t at low
    change t ≤ hi z a + upper x z at high
    let k := max (lo z a) (t - upper x z)
    have lk : lo z a ≤ k := Nat.le_max_left _ _
    have uk : k ≤ hi z a := Nat.max_le.mpr ⟨row_bounds _ _, by omega⟩
    have lu := bounds x z
    have kl : k + lower x z ≤ t := by unfold k; omega
    have ku : t ≤ k + upper x z := by unfold k; omega
    obtain ⟨s, hB, hz, hx, hs⟩ := ih (t := t-k)
      (fun b hb => bx b (by simp [hb])) (by omega) (by omega)
    have ha : a ≤ s.count B := by rw [hB]; exact bx a (by simp)
    obtain ⟨p, q, rfl, hp, hq⟩ := cut (k := k) ha
      (by unfold lo; rw [hz.countP_eq]; exact lk)
      (by unfold hi; rw [hz.countP_eq]; exact uk)
    refine ⟨p ++ A :: q, by simpa using hB, ?_, ?_, ?_⟩
    · rw [insert_other (show A ≠ B by decide) (show A ≠ C by decide)]
      exact hz
    · have ins := insert_same (show A ≠ B by decide) p q
      rw [hp] at ins
      exact ins.trans (hx.cons a)
    · rw [add_wins, hs, hq]
      omega

/-- A fixed pair of gap lists admits the full integer interval of third
scores. No equality of lengths or prescribed scores is needed here. -/
theorem interval {n t : Nat} {x z : Vec}
    (bx : Box n x) (bz : Box n z) (low : lower x z ≤ t) (high : t ≤ upper x z) :
    ∃ s : Word, s.count A = x.length ∧ s.count B = n ∧ s.count C = z.length ∧
      wins A B s = x.sum ∧ wins B C s + z.sum = n * z.length ∧ wins C A s = t := by
  obtain ⟨s, hb, hz, hx, ht⟩ := at_slots bx bz low high
  have ha := (positions_length s (show A ≠ B by decide)).symm.trans hx.length_eq
  have hc := (positions_length s (show C ≠ B by decide)).symm.trans hz.length_eq
  refine ⟨s, ha, hb, hc, ?_, ?_, ht⟩
  · exact (positions_scores s (show A ≠ B by decide)).1.trans (perm_sum hx)
  · rw [← perm_sum hz, (positions_scores s (show C ≠ B by decide)).2, hb, hc]

theorem positions_box (s : Word) (d : Face) :
    Box (s.count B) (positions d s) := by
  induction s with
  | nil => simp [Box, positions]
  | cons f s ih =>
    intro a ha
    by_cases h : f = B
    · subst f
      simp only [positions, ite_true, List.mem_map] at ha
      obtain ⟨b,hb,rfl⟩ := ha
      rw [List.count_cons_self]
      exact Nat.succ_le_succ (ih _ hb)
    · rw [List.count_cons_of_ne h]
      simp only [positions, ite_eq_right h] at ha
      split at ha
      · rcases List.mem_cons.mp ha with rfl|ha
        · exact Nat.zero_le _
        · exact ih _ ha
      · exact ih _ ha

theorem add_low_c (x z : Vec) :
    lower x (0 :: z) = lower x z ∧ upper x z ≤ upper x (0 :: z) := by
  induction x with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons a x ih =>
    change lo (0 :: z) a + lower x (0 :: z) = lo z a + lower x z ∧
      hi z a + upper x z ≤ hi (0 :: z) a + upper x (0 :: z)
    rw [ih.1]
    exact ⟨by simp [lo],
      Nat.add_le_add (by simp [hi, List.countP_cons]) ih.2⟩

theorem positions_bounds (s : Word) :
    lower (positions A s) (positions C s) ≤ wins C A s ∧
    wins C A s ≤ upper (positions A s) (positions C s) := by
  induction s with
  | nil => exact ⟨.refl, .refl⟩
  | cons f s ih =>
    cases f with
    | A =>
      have ll : lo (positions C s) 0 ≤ s.count C :=
        by rw [← positions_length s (show C ≠ B by decide)]; exact List.countP_le_length
      have hh : hi (positions C s) 0 = s.count C := by
        simp [hi, positions_length s (show C ≠ B by decide)]
      simp only [positions, wins, show A ≠ B by decide, show A ≠ C by decide,
        ite_false, ite_true]
      exact ⟨Nat.add_le_add ll ih.1, Nat.add_le_add (by rw [hh]; exact Nat.le_refl _) ih.2⟩
    | B =>
      simpa [positions, wins, lower, upper, List.map_map, Function.comp_def,
        hi, lo, List.countP_map] using! ih
    | C =>
      obtain ⟨l,u⟩ := add_low_c (positions A s) (positions C s)
      simpa [positions, wins, l] using And.intro ih.1 (Nat.le_trans ih.2 u)

/-- Exact criterion for the third score with both gap multisets prescribed. -/
theorem fixed_iff {n t : Nat} {x z : Vec} :
    (∃ s : Word, s.count B = n ∧ (positions C s).Perm z ∧
      (positions A s).Perm x ∧ wins C A s = t) ↔
    Box n x ∧ Box n z ∧ lower x z ≤ t ∧ t ≤ upper x z := by
  constructor
  · rintro ⟨s, rfl, hz, hx, rfl⟩
    refine ⟨fun a h => positions_box s A a (hx.mem_iff.mpr h),
      fun a h => positions_box s C a (hz.mem_iff.mpr h), ?_⟩
    have l : lo (positions C s) = lo z := funext fun _ => hz.countP_eq _
    have u : hi (positions C s) = hi z := funext fun _ => hz.countP_eq _
    have h := positions_bounds s
    unfold lower upper at h ⊢
    rwa [l, u, perm_sum (hx.map _), perm_sum (hx.map _)] at h
  · exact fun ⟨bx,bz,l,u⟩ => at_slots bx bz l u

end Construct

theorem slots_realize {n w : Nat} {x z : Vec} (lx : x.length = n) (lz : z.length = n)
    (bx : Box n x) (bz : Box n z) (sx : x.sum = w) (sz : w + z.sum = n*n)
    (low : lower x z ≤ w) (high : w ≤ upper x z) : Attain n w := by
  obtain ⟨s, ha, hb, hc, hab, hbc, hca⟩ := Construct.interval bx bz low high
  rw [lz] at hbc
  exact ⟨s, ha.trans lx, hb, hc.trans lz, hab.trans sx, by omega, hca⟩

end Dice
end

section -- Recurrence

namespace Dice

def someLe (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n + 1 => f (n + 1) || someLe f n

theorem someLe_iff (f : Nat → Bool) (n : Nat) :
    someLe f n = true ↔ ∃ i ≤ n, f i = true := by
  induction n with
  | zero => simp [someLe]
  | succ n ih =>
    rw [someLe, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, Nat.le_refl _, h⟩
      · exact ⟨i, Nat.le_succ_of_le hi, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.le_succ_iff.mp hi with hi | rfl
      · exact Or.inr ⟨i, hi, h⟩
      · exact Or.inl h

/-- Peel off level zero, retaining i and j positive entries respectively.
The zero entries of x earn (a-i)*c comparisons before the recursive call. -/
def slotsDP : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, a, c, s, t, u => s == 0 && t == 0 && decide (u ≤ a*c)
  | k + 1, a, c, s, t, u =>
    someLe (fun i =>
      decide (i ≤ s) && decide (s ≤ (k+1)*i) &&
      someLe (fun j =>
        decide (j ≤ t) && decide (t ≤ (k+1)*j) &&
        decide (u - (a-i)*c ≤ i*j) &&
        slotsDP k i j (s-i) (t-j) (u - (a-i)*c)) c) a

def strip : Vec → Vec
  | [] => []
  | 0 :: x => strip x
  | (b+1) :: x => b :: strip x

theorem strip_length (x : Vec) : (strip x).length ≤ x.length := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons b x ih =>
    cases b
    · exact Nat.le_succ_of_le ih
    · exact Nat.succ_le_succ ih

theorem strip_sum (x : Vec) : x.sum = (strip x).sum + (strip x).length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b <;> simp only [strip, List.sum_cons, List.length_cons] <;> omega

theorem strip_box {k : Nat} {x : Vec} (h : Box (k+1) x) :
    Box k (strip x) := by
  induction x with
  | nil => simp [strip, Box]
  | cons b x ih =>
    simp only [Box, List.forall_mem_cons] at h
    have hx := ih h.2
    cases b with
    | zero => exact hx
    | succ b => exact List.forall_mem_cons.mpr ⟨Nat.le_of_succ_le_succ h.1, hx⟩

theorem sum_le_box {k : Nat} {x : Vec} (h : Box k x) :
    x.sum ≤ k*x.length := by
  induction x with
  | nil => simp
  | cons b x ih =>
    simp only [Box, List.forall_mem_cons] at h
    rw [List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (ih h.2) h.1

theorem strip_bound {k : Nat} {x : Vec} (h : Box (k+1) x) :
    (strip x).length ≤ x.sum ∧ x.sum ≤ (k+1)*(strip x).length := by
  have hs := sum_le_box (strip_box h)
  rw [strip_sum, Nat.succ_mul]
  omega

theorem hi_zero (z : Vec) : hi z 0 = z.length := by
  induction z with
  | nil => rfl
  | cons b z ih =>
    simp only [hi, List.countP_cons, Nat.zero_le, decide_true, ite_true,
      List.length_cons] at ih ⊢
    rw [ih]

theorem hi_succ (z : Vec) (b : Nat) :
    hi z (b+1) = hi (strip z) b := by
  induction z with
  | nil => rfl
  | cons d z ih =>
    cases d <;> simp [hi, strip, List.countP_cons] at ih ⊢ <;> rw [ih]

theorem strip_upper (x z : Vec) :
    upper x z = upper (strip x) (strip z) + (x.length - (strip x).length)*z.length := by
  induction x with
  | nil => simp [upper, strip]
  | cons b x ih =>
    cases b with
    | zero =>
      rw [show upper (0 :: x) z = hi z 0 + upper x z from List.sum_cons,
        hi_zero, ih, strip, List.length_cons, Nat.succ_sub (strip_length x),
        Nat.succ_mul]
      omega
    | succ b =>
      simp only [upper, strip, List.map_cons, List.sum_cons, List.length_cons,
        Nat.succ_sub_succ_eq_sub, hi_succ] at ih ⊢
      rw [ih, Nat.add_assoc]

theorem upper_bound (x z : Vec) : upper x z ≤ x.length*z.length := by
  induction x with
  | nil => simp [upper]
  | cons b x ih =>
    rw [show upper (b :: x) z = hi z b + upper x z from List.sum_cons,
      List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih List.countP_le_length

/-- Invert stripping by raising all entries and supplying the missing zeros. -/
def pad (m : Nat) (x : Vec) : Vec := List.replicate m 0 ++ x.map Nat.succ

theorem pad_length (m : Nat) (x : Vec) :
    (pad m x).length = m + x.length := by simp [pad]

theorem strip_pad (m : Nat) (x : Vec) : strip (pad m x) = x := by
  induction m with
  | zero =>
    simp only [pad, List.replicate_zero, List.nil_append]
    induction x with
    | nil => rfl
    | cons b x ih => simp [strip, ih]
  | succ m ih => simpa [pad, List.replicate_succ, strip] using ih

theorem pad_box {k : Nat} {x : Vec} (h : Box k x) (m : Nat) :
    Box (k+1) (pad m x) := by
  intro b hb
  simp only [pad, List.mem_append, List.mem_replicate, List.mem_map] at hb
  rcases hb with ⟨_, rfl⟩ | ⟨v, hv, rfl⟩
  · exact Nat.zero_le _
  · exact Nat.succ_le_succ (h v hv)

theorem zeros_box (a : Nat) : Box 0 (pad a []) := by
  simp [Box, pad, List.mem_replicate]

theorem slotsDP_iff {k a c s t u : Nat} :
    slotsDP k a c s t u = true ↔
    ∃ x z : Vec, x.length = a ∧ z.length = c ∧ Box k x ∧ Box k z ∧
      x.sum = s ∧ z.sum = t ∧ u ≤ upper x z := by
  induction k generalizing a c s t u with
  | zero =>
    simp only [slotsDP, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, hu⟩
      refine ⟨pad a [], pad c [], by simp [pad_length], by simp [pad_length],
        zeros_box _, zeros_box _, ?_, ?_, ?_⟩
      · rw [strip_sum, strip_pad]; rfl
      · rw [strip_sum, strip_pad]; rfl
      · simpa [strip_upper (pad a []) (pad c []), strip_pad, pad_length,
          show upper [] [] = 0 from rfl] using hu
    · rintro ⟨x, z, rfl, rfl, hx, hz, rfl, rfl, hu⟩
      have xs := sum_le_box hx
      have zs := sum_le_box hz
      simp only [Nat.zero_mul] at xs zs
      exact ⟨⟨Nat.eq_zero_of_le_zero xs, Nat.eq_zero_of_le_zero zs⟩,
        Nat.le_trans hu (upper_bound x z)⟩
  | succ k ih =>
    simp only [slotsDP, someLe_iff, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨i, hi, ⟨his, _⟩, j, hj, ⟨⟨hjt, _⟩, _⟩,
        x, z, hxi, hzj, hx, hz, hs, ht, hu⟩
      have ha : (pad (a-i) x).length = a := by rw [pad_length, hxi, Nat.sub_add_cancel hi]
      have hc : (pad (c-j) z).length = c := by rw [pad_length, hzj, Nat.sub_add_cancel hj]
      refine ⟨_, _, ha, hc, pad_box hx _, pad_box hz _, ?_, ?_, ?_⟩
      · rw [strip_sum, strip_pad, hs, hxi, Nat.sub_add_cancel his]
      · rw [strip_sum, strip_pad, ht, hzj, Nat.sub_add_cancel hjt]
      · rw [strip_upper, strip_pad, strip_pad, ha, hc, hxi]
        exact Nat.sub_le_iff_le_add.mp hu
    · rintro ⟨x, z, rfl, rfl, hx, hz, rfl, rfl, hu⟩
      rw [strip_upper] at hu
      have h := Nat.sub_le_iff_le_add.mpr hu
      refine ⟨_, strip_length x, strip_bound hx, _, strip_length z,
        ⟨strip_bound hz, Nat.le_trans h (upper_bound _ _)⟩, _, _, rfl, rfl,
        strip_box hx, strip_box hz, ?_, ?_, h⟩
      · rw [strip_sum x, Nat.add_sub_cancel]
      · rw [strip_sum z, Nat.add_sub_cancel]

theorem slotsDP_six_22 : slotsDP 6 6 6 22 14 22 = false := by decide +kernel

end Dice
end

section -- Balanced

namespace Dice

/-- A vector with r high entries, all others at the integer part q. -/
def flat (a q r : Nat) : Vec :=
  List.replicate (a-r) q ++ List.replicate r (q+1)

theorem sum_copies (n b : Nat) : (List.replicate n b).sum = n*b := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem flat_spec {a q r k : Nat} (ha : 0 < a) (hr : r < a)
    (hs : a*q + r ≤ a*k) :
    (flat a q r).length = a ∧ Box k (flat a q r) ∧ (flat a q r).sum = a*q + r := by
  have hq := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) hs) ha
  refine ⟨by simp [flat, Nat.sub_add_cancel (Nat.le_of_lt hr)], ?_, ?_⟩
  · intro v hv
    simp only [flat, List.mem_append, List.mem_replicate] at hv
    rcases hv with ⟨_, rfl⟩ | ⟨hne, rfl⟩
    · exact hq
    · exact Nat.lt_of_mul_lt_mul_left (show a*q < a*k by omega)
  · rw [flat, List.sum_append, sum_copies, sum_copies, Nat.mul_succ,
      ← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hr)]

theorem flat_lower {p q : Nat} (hp : p ≤ q) (a c r u : Nat) :
    lower (flat a q r) (flat c p u) = if p = q then (a-r)*u else 0 := by
  have h₁ : ¬ q < p := by omega
  have h₂ : ¬ q+1 < p := by omega
  have h₃ : ¬ q+1 < p+1 := by omega
  have h₄ : q < p+1 ↔ p = q := by omega
  simp only [lower, flat, List.map_append, List.map_replicate, List.sum_append,
    sum_copies, lo, List.countP_append, List.countP_replicate, decide_eq_true_eq,
    h₁, h₂, h₃, h₄]
  by_cases h : p = q <;> simp [h]

theorem four_product (x y : Nat) : 4*x*y ≤ (x+y)*(x+y) := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    grind

theorem quarter_bound {a c r u : Nat} (ha : 0 < a) (hr : r ≤ a)
    (h : a*u ≤ c*r) : 4*((a-r)*u) ≤ a*c := by
  have hprod := four_product (a-r) r
  rw [Nat.sub_add_cancel hr] at hprod
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    a*(4*((a-r)*u)) = 4*(a-r)*(a*u) := by grind
    _ ≤ 4*(a-r)*(c*r) := Nat.mul_le_mul_left _ h
    _ = 4*(a-r)*r*c := by grind
    _ ≤ a*a*c := Nat.mul_le_mul_right c hprod
    _ = a*(a*c) := Nat.mul_assoc _ _ _

/-- When the first average is at least the second, grouping each vector on
its two adjacent integer levels yields xᵢ < zⱼ for at most a quarter of pairs. -/
theorem central_pair {k a c s t : Nat} (ha : 0 < a) (hc : 0 < c)
    (hs : s ≤ a*k) (ht : t ≤ c*k) (h : a*t ≤ c*s) :
    ∃ x z : Vec, x.length = a ∧ z.length = c ∧ Box k x ∧ Box k z ∧
      x.sum = s ∧ z.sum = t ∧ 4 * lower x z ≤ a*c := by
  let q := s / a
  let p := t / c
  let r := s % a
  let u := t % c
  have hr : r < a := Nat.mod_lt _ ha
  have hu : u < c := Nat.mod_lt _ hc
  have hs' : a*q + r = s := Nat.div_add_mod _ _
  have ht' : c*p + u = t := Nat.div_add_mod _ _
  obtain ⟨hxa, hx, hxs⟩ := flat_spec ha hr (show a*q + r ≤ a*k by rw [hs']; exact hs)
  obtain ⟨hzc, hz, hzt⟩ := flat_spec hc hu (show c*p + u ≤ c*k by rw [ht']; exact ht)
  refine ⟨_, _, hxa, hzc, hx, hz, hxs.trans hs', hzt.trans ht', ?_⟩
  rw [← ht', ← hs', Nat.mul_add, Nat.mul_add c, Nat.mul_left_comm c a q] at h
  have hp : p ≤ q := by
    apply Nat.le_of_not_gt
    intro hqp
    have hh := Nat.mul_le_mul_left a (Nat.mul_le_mul_left c (show q+1 ≤ p from hqp))
    rw [Nat.mul_succ, Nat.mul_add, Nat.mul_comm a c] at hh
    have := Nat.mul_lt_mul_of_pos_left hr hc
    omega
  rw [flat_lower hp]
  split
  · next heq =>
      rw [heq] at h
      exact quarter_bound ha (Nat.le_of_lt hr) (Nat.le_of_add_le_add_left h)
  · simp

end Dice
end

section -- Fibre

namespace Dice
open Face Transfer

def Scores (a k c p q r : Nat) : Prop :=
  ∃ w : Word, w.count A = a ∧ w.count B = k ∧ w.count C = c ∧
    wins A B w = p ∧ wins B C w = q ∧ wins C A w = r

/-- Between the upper endpoint of one pair of lists and the lower endpoint
of another, only one change of coordinate direction is needed. -/
theorem interpolate {k u : Nat} {x z y v : Vec}
    (bx : Box k x) (bz : Box k z) (by' : Box k y) (bv : Box k v)
    (la : x.length = y.length) (lc : z.length = v.length)
    (sa : x.sum = y.sum) (sc : z.sum = v.sum)
    (high : u ≤ upper x z) (low : lower y v ≤ u) :
    ∃ d e : Vec, d.length = x.length ∧ e.length = z.length ∧
      Box k d ∧ Box k e ∧ d.sum = x.sum ∧ e.sum = z.sum ∧
      lower d e ≤ u ∧ u ≤ upper d e := by
  by_cases mid : lower y z ≤ u
  · obtain ⟨d,ld,bd,sd,l,h⟩ := cross la bx by' (by omega) high mid
    exact ⟨d,z,ld,rfl,bd,bz,sd,rfl,l,h⟩
  · have m := complement y z
    have p := complement y v
    rw [← lc] at p
    have h : y.length*z.length - u ≤ upper v y := by omega
    have f := complement z y
    rw [Nat.mul_comm] at f
    have lu := lower_upper y z
    obtain ⟨e,le,be,se,l,b⟩ := cross lc.symm bv bz (by omega) h (by omega)
    have d := complement e y
    have g := complement y e
    rw [le, ← lc, Nat.mul_comm] at d
    rw [le, ← lc] at g
    exact ⟨y,e,la.symm,le.trans lc.symm,by',be,sa.symm,se.trans sc.symm,by omega,by omega⟩

theorem scores_iff {a k c p q r : Nat} :
    Scores a k c p q r ↔ q ≤ k*c ∧ r ≤ a*c ∧
      slotsDP k a c p (k*c-q) r = true ∧
      slotsDP k c a (k*c-q) p (a*c-r) = true := by
  rw [slotsDP_iff, slotsDP_iff]
  constructor
  · rintro ⟨w,rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨x,z,lx,lz,bx,bz,sx,sz,l,u⟩ := extract_slots w
    have e := complement x z
    have f := complement z x
    rw [lx,lz] at e
    rw [lx,lz,Nat.mul_comm] at f
    exact ⟨by omega, by omega, ⟨x,z,lx,lz,bx,bz,sx,by omega,u⟩,
      ⟨z,x,lz,lx,bz,bx,by omega,sx,by omega⟩⟩
  · rintro ⟨bq,br,⟨x,z,lx,lz,bx,bz,sx,sz,h⟩,⟨v,y,lv,ly,bv,by',sv,sy,l⟩⟩
    have e := complement y v
    rw [ly,lv] at e
    obtain ⟨d,f,ld,lf,bd,bf,sd,sf,lo',hi'⟩ := interpolate bx bz by' bv
      (lx.trans ly.symm) (lz.trans lv.symm) (sx.trans sy.symm) (sz.trans sv.symm) h (by omega)
    obtain ⟨w,wa,wk,wc,wp,wq,wr⟩ := Construct.interval bd bf lo' hi'
    rw [lf,lz] at wq
    exact ⟨w,wa.trans (ld.trans lx),wk,wc.trans (lf.trans lz),wp.trans (sd.trans sx),
      by omega,wr⟩

theorem fibre_interval {a k c p q r₀ r r₁ : Nat}
    (h₀ : Scores a k c p q r₀) (h₁ : Scores a k c p q r₁)
    (l : r₀ ≤ r) (h : r ≤ r₁) : Scores a k c p q r := by
  rw [scores_iff, slotsDP_iff, slotsDP_iff] at *
  obtain ⟨_,_,_,v,y,lv,ly,bv,by',sv,sy,low⟩ := h₀
  obtain ⟨bq,br,⟨x,z,lx,lz,bx,bz,sx,sz,high⟩,_⟩ := h₁
  exact ⟨bq,by omega,⟨x,z,lx,lz,bx,bz,sx,sz,by omega⟩,
    ⟨v,y,lv,ly,bv,by',sv,sy,by omega⟩⟩

theorem sum_bound {n : Nat} {x : Vec} (b : Box n x) : x.sum ≤ x.length*n := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [boxCons] at b
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    have := ih b.2
    omega

/-- A one-sided decision suffices even for the larger region
p/(ak) + q/(kc) ≥ 1, r/(ac) ≥ 1/4. -/
theorem one_sided {a k c p q r : Nat} (ha : 0 < a) (hc : 0 < c)
    (avg : a*(k*c-q) ≤ c*p) (quarter : a*c ≤ 4*r) :
    Scores a k c p q r ↔ q ≤ k*c ∧ slotsDP k a c p (k*c-q) r = true := by
  rw [scores_iff, slotsDP_iff, slotsDP_iff]
  constructor
  · exact fun h => ⟨h.1,h.2.2.1⟩
  · rintro ⟨bq,h⟩
    obtain ⟨x,z,lx,lz,bx,bz,sx,sz,u⟩ := h
    have e := complement z x
    rw [lx,lz,Nat.mul_comm] at e
    have sp := sum_bound bx
    have st := sum_bound bz
    rw [lx,sx] at sp
    rw [lz,sz] at st
    obtain ⟨y,v,ly,lv,by',bv,sy,sv,f⟩ := central_pair ha hc sp st avg
    have g := complement y v
    rw [ly,lv] at g
    exact ⟨bq,by omega,⟨x,z,lx,lz,bx,bz,sx,sz,u⟩,
      ⟨v,y,lv,ly,bv,by',sv,sy,by omega⟩⟩

theorem dominated {a k c p q r : Nat} (ha : 0 < a) (hc : 0 < c)
    (avg : a*(k*c-q) ≤ c*p) (quarter : a*c ≤ 4*r) :
    Scores a k c p q r ↔
      ∃ x z : Vec, x.length = a ∧ z.length = c ∧ Box k x ∧ Box k z ∧
        p ≤ x.sum ∧ q + z.sum ≤ k*c ∧ r ≤ upper x z := by
  rw [one_sided ha hc avg quarter, slotsDP_iff]
  constructor
  · rintro ⟨bq,x,z,lx,lz,bx,bz,sx,sz,h⟩
    exact ⟨x,z,lx,lz,bx,bz,by omega,by omega,h⟩
  · rintro ⟨x,z,lx,lz,bx,bz,sx,sz,h⟩
    obtain ⟨d,ld,bd,sd,ud⟩ := lower_sum bx sx
    obtain ⟨e,le,be,se,ue⟩ := raise_sum bz (t := k*c-q) (by omega)
      (by rw [lz,Nat.mul_comm c k]; omega)
    exact ⟨by omega,d,e,ld.trans lx,le.trans lz,bd,be,sd,se,
      Nat.le_trans h (Nat.le_trans (ud z) (ue d))⟩

theorem down_closed {a k c p q r P Q R : Nat} (ha : 0 < a) (hc : 0 < c)
    (avg : a*(k*c-q) ≤ c*p) (quarter : a*c ≤ 4*r)
    (hp : p ≤ P) (hq : q ≤ Q) (hr : r ≤ R) (h : Scores a k c P Q R) :
    Scores a k c p q r := by
  apply (dominated ha hc avg quarter).mpr
  obtain ⟨w,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨x,z,lx,lz,bx,bz,sx,sz,_,u⟩ := extract_slots w
  exact ⟨x,z,lx,lz,bx,bz,by omega,by omega,by omega⟩

end Dice
end

section -- Six

namespace Dice

/-- Two rectangles contained in the diagram of the slot heights. -/
theorem two_steps (z : Vec) {j k : Nat} (h : j ≤ k) :
    j * hi z j + (k-j) * hi z k ≤ z.sum := by
  induction z with
  | nil => simp [hi]
  | cons b z ih =>
    simp only [hi, List.countP_cons, decide_eq_true_eq, List.sum_cons] at ih ⊢
    by_cases hk : k ≤ b
    · simp only [hk, Nat.le_trans h hk, ite_true, Nat.mul_succ]
      omega
    · by_cases hj : j ≤ b
      · simp only [hk, hj, ite_true, ite_false, Nat.add_zero, Nat.mul_succ]
        omega
      · simp only [hk, hj, ite_false, Nat.add_zero]
        omega

theorem rect (z : Vec) (j : Nat) : j * hi z j ≤ z.sum := by
  simpa using two_steps z (Nat.le_refl j)

theorem line_sum {x z : Vec} (bx : Box 6 x) {a b c : Nat}
    (h : ∀ j ≤ 6, a * hi z j + b * j ≤ c) :
    a * upper x z + b * x.sum ≤ c * x.length := by
  induction x with
  | nil => simp [upper]
  | cons j x ih =>
    obtain ⟨hj,hx⟩ := List.forall_mem_cons.mp bx
    have ht := ih hx
    have hr := h j hj
    rw [show upper (j :: x) z = hi z j + upper x z from List.sum_cons,
      List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_add, Nat.mul_succ]
    omega

theorem six_indices {j : Nat} (hj : j ≤ 6) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega

/-- The slope-one estimate fails only at slot two or slot six.
In those two cases change the slope to bound the same sum. -/
theorem six_obstruction {x z : Vec} (lx : x.length = 6) (lz : z.length = 6)
    (bx : Box 6 x) (sx : 22 ≤ x.sum) (sz : z.sum ≤ 14) : upper x z < 22 := by
  have hl (j : Nat) : hi z j ≤ 6 := lz ▸ (List.countP_le_length (l := z) (p := fun b => decide (j ≤ b)))
  by_cases tall : 2 ≤ hi z 6
  · have line : ∀ j ≤ 6, 3 * hi z j + 2 * j ≤ 18 := by
      intro j hj
      have h := two_steps z hj
      have h' := hl j
      rcases six_indices hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have := line_sum bx line
    omega
  by_cases wide : 6 ≤ hi z 2
  · have line : ∀ j ≤ 6, 2 * hi z j + 3 * j ≤ 18 := by
      intro j hj
      have h' := hl j
      by_cases h2 : 2 ≤ j
      · have h := two_steps z h2
        rcases six_indices hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · omega
    have := line_sum bx line
    omega
  have line : ∀ j ≤ 6, 1 * hi z j + 1 * j ≤ 7 := by
    intro j hj
    have h := rect z j
    have h' := hl j
    rcases six_indices hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have := line_sum bx line
  omega

theorem six_infeasible : ¬ Feasible 6 22 := by
  rintro ⟨x,z,lx,lz,bx,_,sx,sz,h⟩
  exact Nat.not_lt_of_ge h (six_obstruction lx lz bx sx (by omega))

end Dice
end

section -- Spectrum

namespace Dice
open Face

/-- A true test records an upper-end witness at the requested score. -/
def testScore (n w : Nat) : Bool :=
  decide (w ≤ n*n) && slotsDP n n n w (n*n-w) w

def scan (n : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => if testScore n (w+1) then w+1 else scan n w

def endpoint (n : Nat) : Nat := scan n (n*n)

theorem scan_spec (n m : Nat) :
    scan n m ≤ m ∧ (scan n m = 0 ∨ testScore n (scan n m) = true) ∧
    ∀ w ≤ m, testScore n w = true → w ≤ scan n m := by
  induction m with
  | zero => simp [scan]
  | succ m ih =>
    rw [scan]
    split
    · next h => exact ⟨.refl, .inr h, fun _ l _ => l⟩
    · next h =>
      refine ⟨by omega, ih.2.1, ?_⟩
      intro w l hw
      have ne : w ≠ m + 1 := by intro e; rw [e] at hw; contradiction
      exact ih.2.2 w (by omega) hw

theorem equal_scores {n w : Nat} : Attain n w ↔ Scores n n n w w w := Iff.rfl

theorem test_iff {n w : Nat} (hn : 0 < n) (h : n*n ≤ 2*w) :
    testScore n w = true ↔ Attain n w := by
  rw [equal_scores, one_sided hn hn (Nat.mul_le_mul_left n (by omega)) (by omega)]
  simp [testScore]

theorem feasible_iff {n w : Nat} (hn : 0 < n) (h : n*n ≤ 2*w) :
    Feasible n w ↔ Attain n w :=
  (dominated hn hn (Nat.mul_le_mul_left n (by omega)) (by omega)).symm

theorem feasible_mono {n w v : Nat} (h : Feasible n w) (l : v ≤ w) :
    Feasible n v := by
  obtain ⟨x,z,lx,lz,bx,bz,sx,sz,u⟩ := h
  exact ⟨x,z,lx,lz,bx,bz,by omega,by omega,by omega⟩

/-- Maximizing the weakest of the three pair scores gives the same strict
threshold as prescribing all three scores exactly. -/
theorem maximin {n w : Nat} (hn : 0 < n) (h : n*n ≤ 2*w) :
    Attain n w ↔ ∃ p q r, Scores n n n p q r ∧ w ≤ p ∧ w ≤ q ∧ w ≤ r := by
  constructor
  · exact fun a => ⟨w,w,w,a,.refl,.refl,.refl⟩
  · rintro ⟨p,q,r,s,hp,hq,hr⟩
    exact down_closed hn hn (Nat.mul_le_mul_left n (by omega)) (by omega) hp hq hr s

theorem spectrum_iff {n w : Nat} (hn : 0 < n) :
    Spectrum n w ↔ n*n < 2*w ∧ w ≤ endpoint n := by
  obtain ⟨_,hit,bd⟩ := scan_spec n (n*n)
  constructor
  · rintro ⟨h,a⟩
    have tst := (test_iff hn (Nat.le_of_lt h)).mpr a
    exact ⟨h,bd w (by simpa [testScore] using (Bool.and_eq_true _ _).mp tst |>.1) tst⟩
  · rintro ⟨h,l⟩
    unfold endpoint at l
    rcases hit with zero|yes
    · omega
    have h' : n*n ≤ 2*scan n (n*n) := by omega
    have att := (test_iff hn h').mp yes
    exact ⟨h,(feasible_iff hn (by omega)).mp
      (feasible_mono ((feasible_iff hn h').mpr att) l)⟩

theorem endpoint_spec {n : Nat} (hn : 3 ≤ n) :
    Spectrum n (endpoint n) ∧
    (∀ p q r, Scores n n n p q r → min p (min q r) ≤ endpoint n) := by
  obtain ⟨w,hw⟩ := spectrum_nonempty hn
  have pos : 0 < n := by omega
  obtain ⟨hw',le⟩ := (spectrum_iff pos).mp hw
  refine ⟨(spectrum_iff pos).mpr ⟨by omega,.refl⟩, ?_⟩
  intro p q r sc
  by_cases hi : n*n < 2*min p (min q r)
  · have att := (maximin pos (Nat.le_of_lt hi)).mpr ⟨p,q,r,sc,by omega,by omega,by omega⟩
    exact ((spectrum_iff pos).mp ⟨hi,att⟩).2
  · omega

theorem nonempty_iff {n : Nat} : (∃ w, Spectrum n w) ↔ 3 ≤ n := by
  constructor
  · rintro ⟨w,h⟩
    by_cases small : n ≤ 2
    · exact (spectrum_small_empty small h).elim
    · omega
  · exact spectrum_nonempty

theorem spectrum_six_iff {w : Nat} : Spectrum 6 w ↔ 19 ≤ w ∧ w ≤ 21 := by
  constructor
  · rintro ⟨h,hw⟩
    have f := (feasible_iff (n := 6) (by decide) (by omega)).mpr hw
    by_cases large : 22 ≤ w
    · exact (six_infeasible (feasible_mono f large)).elim
    · omega
  · intro h
    have l := ((spectrum_iff (n := 6) (by decide)).mp spectrum_six).2
    exact (spectrum_iff (by decide)).mpr ⟨by omega,by omega⟩

/-- The second test cannot simply be omitted for targets below a quarter. -/
theorem quarter_sharp :
    Scores 2 1 2 1 1 1 ∧ ¬ Scores 2 1 2 1 1 0 := by
  rw [scores_iff, scores_iff]
  decide +kernel

end Dice
end

section -- Chord

namespace Dice

/-- When an average exceeds a threshold, the excesses outweigh the deficits. -/
theorem excess {x : Vec} {f : Nat → Nat} {t k : Nat}
    (h : x.length * k < t * (x.map f).sum) :
    (x.map fun a => k - t * f a).sum < (x.map fun a => t * f a - k).sum := by
  have eq : t * (x.map f).sum + (x.map fun a => k - t * f a).sum =
      x.length * k + (x.map fun a => t * f a - k).sum := by
    clear h
    induction x with
    | nil => simp
    | cons a x ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
      omega
  omega

theorem rectangle_sum (x y : Vec) (f g r s : Nat → Nat)
    (bound : ∀ a ∈ x, ∀ b ∈ y, f a * g b ≤ r a * s b) :
    (x.map f).sum * (y.map g).sum ≤ (x.map r).sum * (y.map s).sum := by
  induction x with
  | nil => simp
  | cons a x ih =>
    obtain ⟨ha,hx⟩ := List.forall_mem_cons.mp bound
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    apply Nat.add_le_add _ (ih hx)
    clear ih hx bound
    induction y with
    | nil => simp
    | cons b y ih =>
      obtain ⟨hb,hy⟩ := List.forall_mem_cons.mp ha
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add hb (ih hy)

/-- The union of three rectangles with corners on the slot diagram fits
inside that diagram. The widths are in increasing order. -/
theorem triple_cost (z : Vec) {a i j : Nat} (ai : a ≤ i) (ij : i ≤ j) :
    a * hi z a + (i-a) * hi z i + (j-i) * hi z j ≤ z.sum := by
  induction z with
  | nil => simp [hi]
  | cons b z ih =>
    simp only [hi, List.countP_cons, decide_eq_true_eq, List.sum_cons] at ih ⊢
    by_cases hj : j ≤ b
    · simp only [hj, Nat.le_trans ij hj, Nat.le_trans ai (Nat.le_trans ij hj),
        ite_true, Nat.mul_succ]
      omega
    · by_cases hi' : i ≤ b
      · simp only [hj, hi', Nat.le_trans ai hi', ite_true, ite_false,
          Nat.add_zero, Nat.mul_succ]
        omega
      · simp only [hj, hi', ite_false, Nat.add_zero]
        split <;> simp only [Nat.add_zero, Nat.mul_succ] <;> omega

theorem pair_cost (z : Vec) {i j : Nat} (h : i ≤ j) :
    i * hi z i + (j-i) * hi z j ≤ z.sum := by
  simpa using triple_cost z (Nat.le_refl i) h

theorem pick_points {x z : Vec} {w t k : Nat} (sx : w ≤ x.sum)
    (u : w ≤ upper x z) (h : x.length*k < t*w) :
    (∃ a ∈ x, k < t*a ∧ k < t*hi z a) ∨
    (∃ a ∈ x, ∃ b ∈ x, t*a ≤ k ∧ k < t*b ∧ k < t*hi z a ∧ t*hi z b ≤ k ∧
      (k-t*a) * (k-t*hi z b) < (t*b-k) * (t*hi z a-k)) := by
  by_cases single : ∃ a ∈ x, k < t*a ∧ k < t*hi z a
  · exact .inl single
  have hx := excess (x := x) (t := t) (k := k) (f := id)
    (by simpa using Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left t sx))
  have hy := excess (x := x) (t := t) (k := k) (f := hi z)
    (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left t u))
  have pair : ∃ a ∈ x, ∃ b ∈ x,
      (k-t*a) * (k-t*hi z b) < (t*b-k) * (t*hi z a-k) := by
    apply Classical.byContradiction
    intro no
    apply Nat.not_le.mpr (Nat.mul_lt_mul_of_lt_of_lt hx hy)
    rw [Nat.mul_comm (x.map fun a => k - t * id a).sum]
    apply rectangle_sum
    intro b hb a ha
    rw [Nat.mul_comm (k - t * hi z b)]
    exact Nat.not_lt.mp fun bad => no ⟨a,ha,b,hb,bad⟩
  obtain ⟨a,ha,b,hb,prod⟩ := pair
  have lj : k < t*b := by
    by_cases hh : t*b ≤ k
    · rw [Nat.sub_eq_zero_of_le hh, Nat.zero_mul] at prod
      omega
    · omega
  have lh : k < t*hi z a := by
    by_cases hh : t*hi z a ≤ k
    · rw [Nat.sub_eq_zero_of_le hh, Nat.mul_zero] at prod
      omega
    · omega
  have li : t*a ≤ k := Nat.not_lt.mp fun l => single ⟨a,ha,l,lh⟩
  have lk : t*hi z b ≤ k := Nat.not_lt.mp fun l => single ⟨b,hb,lj,l⟩
  exact .inr ⟨a,ha,b,hb,li,lj,lh,lk,prod⟩

/-- A score strictly above k/t per face forces either a single point north-east
of (k,k) in the scaled slot diagram, or a chord crossing that region. -/
theorem feasible_chord {n w t k : Nat} (f : Feasible n w) (h : n*k < t*w) :
    (∃ j H : Nat, k < j ∧ k < H ∧ j ≤ t*n ∧ H ≤ t*n ∧ j*H + t*t*w ≤ (t*n)*(t*n)) ∨
    (∃ i j H K : Nat, i ≤ k ∧ k < j ∧ k < H ∧ K ≤ k ∧ j ≤ t*n ∧ H ≤ t*n ∧
      (k-i)*(k-K) < (j-k)*(H-k) ∧ i*H + (j-i)*K + t*t*w ≤ (t*n)*(t*n)) := by
  obtain ⟨x,z,lx,lz,bx,_,sx,sz,u⟩ := f
  have hheight (a : Nat) : t * hi z a ≤ t*n := by
    apply Nat.mul_le_mul_left
    rw [← lz]
    exact List.countP_le_length
  have cost (a b : Nat) (ab : a ≤ b) :
      t*a * (t*hi z a) + (t*b-t*a) * (t*hi z b) + t*t*w ≤ (t*n)*(t*n) := by
    have hc := Nat.mul_le_mul_left (t*t) (Nat.add_le_add_right (pair_cost z ab) w)
    have hsz := Nat.mul_le_mul_left (t*t) sz
    rw [← Nat.mul_sub]
    grind
  rcases pick_points sx u (show x.length*k < t*w by rwa [lx]) with
      ⟨a,ha,l,r⟩ | ⟨a,_,b,hb,li,lj,lh,lk,prod⟩
  · exact .inl ⟨t*a,t*hi z a,l,r,Nat.mul_le_mul_left t (bx a ha),hheight a,
      by simpa using cost a a .refl⟩
  have ab := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt li lj)
  exact .inr ⟨t*a,t*b,t*hi z a,t*hi z b,li,lj,lh,lk,Nat.mul_le_mul_left t (bx b hb),
    hheight a,prod,cost a b (Nat.le_of_lt ab)⟩

/-- For each point, bound the extra area to the right of the first corner.
Exchanging the axes gives the complementary bound above the second corner. -/
def Cover (n k i j H K : Nat) : Prop :=
  ∃ x : List (Nat × Nat), x.length = n ∧ n*k < (x.map Prod.fst).sum ∧
    n*k < (x.map Prod.snd).sum ∧ ∀ p ∈ x, p.1 ≤ n ∧ p.2 ≤ n ∧
    i*H + (j-i)*K + (p.1-i)*(p.2-K) + (p.1-j)*p.2 < n*(n-k)

theorem falling (z : Vec) {a b : Nat} (h : a ≤ b) : hi z b ≤ hi z a := by
  apply List.countP_mono_left
  intro p _ hp
  exact decide_eq_true (Nat.le_trans h (of_decide_eq_true hp))

theorem third_cost (z : Vec) {i j : Nat} (ij : i ≤ j) (a : Nat) :
    i * hi z i + (j-i) * hi z j + (a-i)*(hi z a-hi z j) +
      (a-j)*hi z a + (hi z a-hi z i)*a ≤ z.sum := by
  by_cases ai : a ≤ i
  · have c := triple_cost z ai ij
    have h := Nat.sub_add_cancel (falling z ai)
    have g := Nat.sub_add_cancel ai
    rw [Nat.sub_eq_zero_of_le ai,Nat.sub_eq_zero_of_le (Nat.le_trans ai ij)]
    apply Nat.le_trans _ c
    exact Nat.le_of_eq (by grind)
  have ia : i ≤ a := by omega
  rw [Nat.sub_eq_zero_of_le (falling z ia)]
  by_cases aj : a ≤ j
  · have c := triple_cost z ia aj
    have h := Nat.sub_add_cancel (falling z aj)
    have g : a-i + (j-a) = j-i := by omega
    rw [Nat.sub_eq_zero_of_le aj]
    apply Nat.le_trans _ c
    exact Nat.le_of_eq (by grind)
  have ja : j ≤ a := by omega
  rw [Nat.sub_eq_zero_of_le (falling z ja)]
  simpa using triple_cost z ij ja

/-- For an integral threshold the chord obstruction retains both orientations
of the full list of points, with a bound on the area of each third rectangle. -/
theorem feasible_cover {n w k : Nat} (f : Feasible n w) (h : n*k < w) :
    (∃ j H : Nat, k < j ∧ k < H ∧ j ≤ n ∧ H ≤ n ∧ j*H < n*(n-k)) ∨
    (∃ i j H K : Nat, i ≤ k ∧ k < j ∧ k < H ∧ K ≤ k ∧ j ≤ n ∧ H ≤ n ∧
      (k-i)*(k-K) < (j-k)*(H-k) ∧ i*H+(j-i)*K < n*(n-k) ∧
      Cover n k i j H K ∧ Cover n k K H j i) := by
  obtain ⟨x,z,lx,lz,bx,_,sx,sz,u⟩ := f
  have hheight (a : Nat) : hi z a ≤ n := by
    rw [← lz]
    exact List.countP_le_length
  have by_area : z.sum < n*(n-k) := by rw [Nat.mul_sub]; omega
  have pick := pick_points sx u (show x.length*k < 1*w by simpa [lx] using h)
  simp only [Nat.one_mul] at pick
  rcases pick with ⟨a,ha,l,r⟩ | ⟨a,_,b,hb,li,lj,lh,lk,prod⟩
  · have cost : a*hi z a ≤ z.sum := by simpa using pair_cost z (Nat.le_refl a)
    exact .inl ⟨a,hi z a,l,r,bx a ha,hheight a,Nat.lt_of_le_of_lt cost by_area⟩
  have ab := Nat.le_trans li (Nat.le_of_lt lj)
  refine .inr ⟨a,b,hi z a,hi z b,li,lj,lh,lk,bx b hb,hheight a,prod,
    Nat.lt_of_le_of_lt (pair_cost z ab) by_area,?_,?_⟩
  · refine ⟨x.map fun p => (p,hi z p), by simpa using lx, ?_, ?_, ?_⟩
    · simpa [Function.comp_def] using Nat.lt_of_lt_of_le h sx
    · simpa [Function.comp_def,upper] using Nat.lt_of_lt_of_le h u
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      refine ⟨bx q hq,hheight q,?_⟩
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (third_cost z ab q)) by_area
  · refine ⟨x.map fun p => (hi z p,p), by simpa using lx, ?_, ?_, ?_⟩
    · simpa [Function.comp_def,upper] using Nat.lt_of_lt_of_le h u
    · simpa [Function.comp_def] using Nat.lt_of_lt_of_le h sx
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      refine ⟨hheight q,bx q hq,?_⟩
      simp only
      have cost := third_cost z ab q
      have g := Nat.sub_add_cancel (falling z ab)
      have g' := Nat.sub_add_cancel ab
      have e : hi z b * b + (hi z a - hi z b) * a =
          a * hi z a + (b-a) * hi z b := by grind
      rw [e, Nat.mul_comm (hi z q-hi z b)]
      omega

end Dice
end

section -- Split

namespace Dice

/-- Every point pays for any area that is not already in the two rectangles.
Two diagonal lines consequently bound the two groups of points. -/
theorem point_lines {n i j K x y s : Nat} (hx : x ≤ n) (hy : y ≤ n)
    (he : (x-i)*(y-K) + (x-j)*y ≤ s)
    (hs : s+1+K ≤ n) (ht : s+(n-j) ≤ K) :
    (K < y → x+y ≤ n+i) ∧ (y ≤ K → x+y ≤ j+K) := by
  constructor
  · intro h
    by_cases b : x ≤ i
    · omega
    have e : x-i-1 + 1 = x-i := by omega
    have f : y-K-1 + 1 = y-K := by omega
    have r : (x-i)+(y-K) ≤ (x-i)*(y-K)+1 := by
      rw [← e,← f, Nat.succ_mul,Nat.mul_succ]
      omega
    omega
  · intro h
    by_cases b : x ≤ j
    · omega
    have := Nat.mul_le_mul_right y (show 1 ≤ x-j by omega)
    rw [Nat.one_mul] at this
    omega

theorem count_lines (xs : List (Nat × Nat)) {n i j K : Nat} (hk : K ≤ n)
    (lines : ∀ p ∈ xs, p.2 ≤ n ∧ (K < p.2 → p.1+p.2 ≤ n+i) ∧
      (p.2 ≤ K → p.1+p.2 ≤ j+K)) :
    ∃ r, (xs.map Prod.snd).sum + r*(n-K) ≤ xs.length*n ∧
      (xs.map Prod.fst).sum + (xs.map Prod.snd).sum + r*(n+i) ≤
      xs.length*(n+i) + r*(j+K) := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons p xs ih =>
    obtain ⟨⟨h,a,b⟩,tail⟩ := List.forall_mem_cons.mp lines
    obtain ⟨r,c,d⟩ := ih tail
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    by_cases small : p.2 ≤ K
    · refine ⟨r+1,?_⟩
      simp only [Nat.succ_mul]
      have := b small
      omega
    · exact ⟨r,by have := a (by omega); omega⟩

theorem integral_cut {k D R r : Nat}
    (lo : k ≤ D+1) (hi : D ≤ k+2) (eq : D+R = 2*k)
    (loss : r*D+2 < k*k+k) : r ≤ R := by
  apply Nat.le_of_not_lt
  intro bad
  have a : D+1-k+k=D+1 := by omega
  have b : k+2-D+D=k+2 := by omega
  have id : (R+1)*D+2 = k*k+k+(D+1-k)*(k+2-D) := by grind
  have m := Nat.mul_le_mul_right D (show R+1 ≤ r by omega)
  omega

theorem split_limit {n k i j K r S : Nat}
    (l : 30 ≤ n-k) (g : 3*(n-k) < 2*k) (e : n*(n-k) = k*k+S)
    (small : S+2 ≤ k) (le : j ≤ n)
    (case' : (i+K=n-k ∧ i+(n-j)=1) ∨ (i+K=n-k+1 ∧ i+(n-j)=3))
    (h : r*(n-K) < n*(n-k)) :
    n*(n+i) + r*(j+K) ≤ 2*(n*k) + r*(n+i) := by
  let D := n-K
  let R := 2*k-D
  have hd : k ≤ D+1 ∧ D ≤ k+2 := by omega
  have eq : D+R = 2*k := by omega
  have hr := integral_cut hd.1 hd.2 eq (show r*D+2 < k*k+k by unfold D;omega)
  have mono : r*(j+K) + R*(n+i) ≤ R*(j+K) + r*(n+i) := by
    have m := Nat.mul_le_mul_left (R-r) (show n+i ≤ j+K by omega)
    have x : R-r+r=R := by omega
    have a := congrArg (fun t => t*(n+i)) x
    have b := congrArg (fun t => t*(j+K)) x
    grind
  suffices n*(n+i) + R*(j+K) ≤ 2*(n*k) + R*(n+i) by omega
  have de : D+K=n := by omega
  have ne : n-k+k=n := by omega
  have je : n-j+j = n := by omega
  have rel : n*n = n*k+k*k+S := by grind
  rcases case' with ⟨x,y⟩|⟨x,y⟩
  · have i0 : i = 0 ∨ i = 1 := by omega
    have b : i*i+i ≤ 2 := by rcases i0 with h|h <;> simp [h]
    have id : n*(n+i)+R*(j+K)+k = 2*(n*k)+R*(n+i)+S+i*i+i := by grind
    omega
  · have b : i*i+i ≤ 12 := by
      have := Nat.mul_self_le_mul_self (show i ≤ 3 by omega)
      omega
    have id : n*(n+i)+R*(j+K)+3*k+2 =
        2*(n*k)+R*(n+i)+S+n+i*i+i := by grind
    omega

/-- The number of points below each of the two possible chords must be integral. -/
theorem split_impossible {n k i j K S : Nat}
    (l : 30 ≤ n-k) (g : 3*(n-k) < 2*k) (e : n*(n-k) = k*k+S)
    (small : S+2 ≤ k) (hij : i ≤ j) (le : j ≤ n)
    (case' : (i+K=n-k ∧ i+(n-j)=1) ∨ (i+K=n-k+1 ∧ i+(n-j)=3))
    (cost : i*n+(j-i)*K < n*(n-k)) (c : Cover n k i j n K) : False := by
  let s := n*(n-k) - (i*n+(j-i)*K) - 1
  have budget : s+1 + (i*n+(j-i)*K) = n*(n-k) := by omega
  have js : j-i+i=j := by omega
  have sub : n-j+j=n := by omega
  have bounds : s+1+K ≤ n ∧ s+(n-j) ≤ K := by
    rcases case' with ⟨a,b⟩|⟨a,b⟩
    · have eq : s+1 = K := by grind
      omega
    · have eq : s+1+n = 3*K := by grind
      omega
  obtain ⟨xs,len,sx,sy,all⟩ := c
  have lines := count_lines xs (i:=i) (j:=j) (show K ≤ n by omega) (by
    intro p hp
    obtain ⟨a,b,d⟩ := all p hp
    exact ⟨b,point_lines a b (s:=s) (by omega) bounds.1 bounds.2⟩)
  obtain ⟨r,y,both⟩ := lines
  rw [len] at y both
  have cut : r*(n-K) < n*(n-k) := by rw [Nat.mul_sub n n k];omega
  have := split_limit l g e small le case' cut
  omega

/-- The same diagonal test, with the integer quotient computed directly. -/
def diagonalTest (n k i j H K : Nat) : Bool :=
  let s := n*(n-k) - (i*H+(j-i)*K) - 1
  let R := (n*(n-k)-1)/(n-K)
  decide (s+1+K ≤ n ∧ s+(n-j) ≤ K ∧ n+i ≤ j+K ∧
    n*(n+i) + R*(j+K) ≤ 2*(n*k) + R*(n+i) + 1)

theorem diagonal_excludes {n k i j H K : Nat} (kn : k < n) (hk : K ≤ k)
    (ok : diagonalTest n k i j H K = true) (c : Cover n k i j H K) : False := by
  obtain ⟨xs,len,sx,sy,all⟩ := c
  simp only [diagonalTest,decide_eq_true_eq] at ok
  obtain ⟨hs,ht,jk,test⟩ := ok
  have lines := count_lines xs (i:=i) (j:=j) (show K ≤ n by omega) (by
    intro p hp
    obtain ⟨a,b,d⟩ := all p hp
    exact ⟨b,point_lines a b (s:=n*(n-k)-(i*H+(j-i)*K)-1) (by omega) hs ht⟩)
  obtain ⟨r,y,both⟩ := lines
  rw [len] at y both
  let R := (n*(n-k)-1)/(n-K)
  have hr : r ≤ R := by
    apply (Nat.le_div_iff_mul_le (show 0 < n-K by omega)).mpr
    rw [Nat.mul_sub n n k]
    omega
  have mono : r*(j+K) + R*(n+i) ≤ R*(j+K) + r*(n+i) := by
    have m := Nat.mul_le_mul_left (R-r) jk
    have x : R-r+r=R := by omega
    have a := congrArg (fun t => t*(n+i)) x
    have b := congrArg (fun t => t*(j+K)) x
    grind
  unfold R at mono
  omega

end Dice
end

section -- Area

namespace Dice

/-- Here the excess height is at least the excess width.
Multiplication by the width absorbs the strict chord inequality.
The remaining comparison is k (H-k) ≥ (j-k) (k-K). -/
theorem taller {n k i j H K : Nat}
    (h1 : i ≤ k) (h2 : k < j) (h3 : j ≤ H) (h4 : K ≤ k) (h6 : H ≤ n)
    (h7 : (k-i)*(k-K) < (j-k)*(H-k)) :
    k*(k*k) + (j-k)*(k*k) < k*(i*H + (j-i)*K) + (j-k)*((n-k)*(k+(j-k))) := by
  have chord := Nat.mul_lt_mul_of_pos_left h7 (show 0 < j by omega)
  have tall := Nat.mul_le_mul_left i
    (Nat.mul_le_mul (show j-k ≤ H-k by omega) (show k-K ≤ k by omega))
  have top := Nat.mul_le_mul_left (j*(j-k)) (show H-k ≤ n-k by omega)
  have eq : (k-i) + i = k := by omega
  have eq' : (k-K) + K = k := by omega
  have eq₁ : (j-k) + k = j := by omega
  have eq₂ : (H-k) + k = H := by omega
  have eq₃ : (j-i) + i = j := by omega
  have fin := Nat.add_lt_add_of_lt_of_le (Nat.lt_of_lt_of_le chord
    (show j * ((j-k)*(H-k)) ≤ j*(j-k)*(n-k) by rwa [← Nat.mul_assoc])) tall
  have id : k*(k*k) + (j-k)*(k*k) + i*((H-k)*k) =
      k*(i*H + (j-i)*K) + (j*((k-i)*(k-K)) + i*((j-k)*(k-K))) := by
    grind
  have bound := Nat.add_lt_add_left fin (k*(i*H + (j-i)*K))
  rw [← id] at bound
  rw [← Nat.add_assoc, Nat.add_lt_add_iff_right] at bound
  rw [Nat.add_sub_of_le (by omega : k ≤ j), Nat.mul_comm (n-k), ← Nat.mul_assoc (j-k) j,
    Nat.mul_comm (j-k) j]
  exact bound

theorem chord_area {n k i j H K : Nat}
    (h1 : i ≤ k) (h2 : k < j) (h3 : k < H) (h4 : K ≤ k)
    (h5 : j ≤ n) (h6 : H ≤ n) (h7 : (k-i)*(k-K) < (j-k)*(H-k)) :
    let d := min (j-k) (H-k)
    k*(k*k) + d*(k*k) < k*(i*H + (j-i)*K) + d*((n-k)*(k+d)) := by
  by_cases h : j ≤ H
  · rw [Nat.min_eq_left (show j-k ≤ H-k by omega)]
    exact taller h1 h2 h h4 h6 h7
  · have h7' : (k-K)*(k-i) < (H-k)*(j-k) := by
      rwa [Nat.mul_comm, Nat.mul_comm (H-k)]
    have symm : i*H + (j-i)*K = K*j + (H-K)*i := by
      have : (j-i) + i = j := by omega
      have : (H-K) + K = H := by omega
      grind
    rw [Nat.min_eq_right (show H-k ≤ j-k by omega),symm]
    exact taller h4 h3 (by omega) h1 h5 h7'

end Dice
end

section -- Lattice

namespace Dice.Lattice
open Face

/-- Common denominator for exact balance, in lowest common grid units. -/
def den (a k c : Nat) : Nat := Nat.gcd (a*k) (Nat.gcd (k*c) (a*c))

/-- The three ratios coincide and their common value exceeds one half. -/
def Strict (a k c p q r : Nat) : Prop :=
  a*k < 2*p ∧ p*(k*c) = q*(a*k) ∧ p*(a*c) = r*(a*k)

/-- All three ratios equal the grid point i/g. -/
def At (a k c i p q r : Nat) : Prop :=
  den a k c * p = i*(a*k) ∧ den a k c * q = i*(k*c) ∧ den a k c * r = i*(a*c)

/-- A single triple reaches at least i/g in all three contests. -/
def Dominates (a k c i : Nat) : Prop :=
  ∃ p q r, Scores a k c p q r ∧
    i*(a*k) ≤ den a k c * p ∧ i*(k*c) ≤ den a k c * q ∧ i*(a*c) ≤ den a k c * r

theorem pos {a k c : Nat} (ha : 0 < a) (hk : 0 < k) :
    0 < den a k c := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ha hk)

theorem transfer_ratio {u v p q i g : Nat} (hu : 0 < u)
    (e : p*v = q*u) (h : g*p = i*u) : g*q = i*v := by
  apply Nat.eq_of_mul_eq_mul_left hu
  calc
    u*(g*q) = g*(q*u) := by ac_rfl
    _ = g*(p*v) := by rw [e]
    _ = (g*p)*v := by ac_rfl
    _ = u*(i*v) := by rw [h]; ac_rfl

theorem equal_ratios {u v p q i g : Nat} (hg : 0 < g)
    (h : g*p = i*u) (h' : g*q = i*v) : p*v = q*u := by
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, h, h']
  ac_rfl

theorem strict_half {u p i g : Nat}
    (e : g*p = i*u) (h : g < 2*i) (hu : 0 < u) : u < 2*p := by
  apply Nat.lt_of_mul_lt_mul_left (a := g)
  rw [Nat.mul_left_comm, e, ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right h hu

/-- Arithmetic characterization before imposing realizability. The first
denominator divides each of p·ak, p·kc, p·ac, hence also p·g. -/
theorem strict_iff {a k c p q r : Nat} (ha : 0 < a) (hk : 0 < k) :
    Strict a k c p q r ↔ ∃ i, den a k c < 2*i ∧ At a k c i p q r := by
  have hu := Nat.mul_pos ha hk
  have hg := pos (c := c) ha hk
  constructor
  · rintro ⟨h,e,f⟩
    have d : a*k ∣ den a k c * p := by
      unfold den
      rw [← Nat.gcd_mul_right, ← Nat.gcd_mul_right]
      refine Nat.dvd_gcd (Nat.dvd_mul_right _ _) (Nat.dvd_gcd ?_ ?_)
      · rw [Nat.mul_comm (k*c), e]
        exact Nat.dvd_mul_left _ _
      · rw [Nat.mul_comm (a*c), f]
        exact Nat.dvd_mul_left _ _
    obtain ⟨i,hi⟩ := d
    rw [Nat.mul_comm (a*k) i] at hi
    refine ⟨i, ?_, hi, transfer_ratio hu e hi, transfer_ratio hu f hi⟩
    have h' := Nat.mul_lt_mul_of_pos_left h hg
    rw [Nat.mul_left_comm _ 2 p, hi, ← Nat.mul_assoc 2 i] at h'
    exact Nat.lt_of_mul_lt_mul_right h'
  · rintro ⟨i,h,e,f,l⟩
    exact ⟨strict_half e h hu, equal_ratios hg e f, equal_ratios hg e l⟩

theorem bounds {a k c p q r : Nat} (h : Scores a k c p q r) :
    p ≤ a*k ∧ q ≤ k*c ∧ r ≤ a*c := by
  obtain ⟨s, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨x,z,lx,lz,bx,_,sx,sz,_,u⟩ := extract_slots s
  have dp := sum_bound bx
  have dr := complement z x
  rw [lx, sx] at dp
  rw [lz, lx, Nat.mul_comm] at dr
  exact ⟨dp, by omega, by omega⟩

instance scoresDecidable (a k c p q r : Nat) : Decidable (Scores a k c p q r) :=
  decidable_of_iff' _ scores_iff

instance dominatesDecidable (a k c i : Nat) : Decidable (Dominates a k c i) :=
  decidable_of_iff (∃ p ≤ a*k, ∃ q ≤ k*c, ∃ r ≤ a*c, Scores a k c p q r ∧
    i*(a*k) ≤ den a k c * p ∧ i*(k*c) ≤ den a k c * q ∧ i*(a*c) ≤ den a k c * r) (by
      constructor
      · rintro ⟨p,_,q,_,r,_,h⟩
        exact ⟨p,q,r,h⟩
      · rintro ⟨p,q,r,h,l⟩
        obtain ⟨bp,bq,br⟩ := bounds h
        exact ⟨p,bp,q,bq,r,br,h,l⟩)

def greatest (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | m+1 => if P (m+1) then m+1 else greatest P m

theorem greatest_iff (P : Nat → Prop) [DecidablePred P]
    (base : P 0) (down : ∀ i j, i ≤ j → P j → P i) (i n : Nat) :
    i ≤ greatest P n ↔ i ≤ n ∧ P i := by
  induction n with
  | zero =>
    rw [greatest]
    exact ⟨fun h => ⟨h,down _ _ h base⟩, And.left⟩
  | succ n ih =>
    rw [greatest]
    split
    · next h => exact ⟨fun l => ⟨l,down _ _ l h⟩, And.left⟩
    · next h =>
      rw [ih]
      constructor
      · exact fun ⟨l,p⟩ => ⟨Nat.le_succ_of_le l,p⟩
      · rintro ⟨l,p⟩
        have neq : i ≠ n+1 := by rintro rfl; contradiction
        exact ⟨by omega,p⟩

/-- Maximize the guaranteed grid index, allowing unbalanced witnesses. -/
def endpoint (a k c : Nat) : Nat :=
  greatest (Dominates a k c) (den a k c)

theorem endpoint_iff {a k c i : Nat} :
    i ≤ endpoint a k c ↔ i ≤ den a k c ∧ Dominates a k c i := by
  apply greatest_iff
  · let s := List.replicate a A ++ List.replicate k B ++ List.replicate c C
    refine ⟨wins A B s, wins B C s, wins C A s, ⟨s, ?_⟩, ?_⟩
    · simp [s, List.count_replicate]
    · simp
  · rintro i j le ⟨p,q,r,h,hp,hq,hr⟩
    exact ⟨p,q,r,h,Nat.le_trans (Nat.mul_le_mul_right _ le) hp,
      Nat.le_trans (Nat.mul_le_mul_right _ le) hq,
      Nat.le_trans (Nat.mul_le_mul_right _ le) hr⟩

theorem exact_score {g u i P : Nat} (hg : 0 < g)
    (d : g ∣ u) (h : i*u ≤ g*P) : ∃ p ≤ P, g*p = i*u := by
  obtain ⟨k, rfl⟩ := d
  rw [Nat.mul_left_comm] at h
  exact ⟨i*k, Nat.le_of_mul_le_mul_left h hg, by ac_rfl⟩

/-- At any strict grid point, simultaneous lower bounds on the probabilities
can be tightened to simultaneous equalities without changing face counts. -/
theorem at_iff {a k c i : Nat} (ha : 0 < a) (hk : 0 < k) (hc : 0 < c)
    (h : den a k c < 2*i) :
    (∃ p q r, Scores a k c p q r ∧ At a k c i p q r) ↔ i ≤ endpoint a k c := by
  rw [endpoint_iff]
  constructor
  · rintro ⟨p,q,r,s,e,f,l⟩
    have hp := Nat.mul_le_mul_left (den a k c) (bounds s).1
    rw [e] at hp
    refine ⟨Nat.le_of_mul_le_mul_right hp (Nat.mul_pos ha hk), p,q,r,s, ?_⟩
    simp [e,f,l]
  · rintro ⟨_,P,Q,R,s,e,f,l⟩
    have hg := pos (c := c) ha hk
    have d : den a k c ∣ Nat.gcd (k*c) (a*c) := Nat.gcd_dvd_right _ _
    obtain ⟨p,lp,ep⟩ := exact_score hg (Nat.gcd_dvd_left _ _) e
    obtain ⟨q,lq,eq⟩ := exact_score hg (Nat.dvd_trans d (Nat.gcd_dvd_left _ _)) f
    obtain ⟨r,lr,er⟩ := exact_score hg (Nat.dvd_trans d (Nat.gcd_dvd_right _ _)) l
    refine ⟨p,q,r,down_closed ha hc ?_ ?_ lp lq lr s,ep,eq,er⟩
    · have h₁ := Nat.mul_lt_mul_of_pos_left (strict_half ep h (Nat.mul_pos ha hk)) hc
      have h₂ := Nat.mul_lt_mul_of_pos_left (strict_half eq h (Nat.mul_pos hk hc)) ha
      rw [show c*(a*k) = a*(k*c) by ac_rfl, Nat.mul_left_comm _ 2 p] at h₁
      rw [Nat.mul_left_comm _ 2 q] at h₂
      rw [Nat.mul_sub]
      omega
    · have := strict_half er h (Nat.mul_pos ha hc)
      omega

/-- All and only the strict grid points up to the endpoint are realized. -/
theorem spectrum_iff {a k c p q r : Nat} (ha : 0 < a) (hk : 0 < k) (hc : 0 < c) :
    Scores a k c p q r ∧ Strict a k c p q r ↔
    ∃ i, den a k c < 2*i ∧ i ≤ endpoint a k c ∧ At a k c i p q r := by
  rw [strict_iff ha hk]
  constructor
  · rintro ⟨s,i,h,b⟩
    exact ⟨i,h,(at_iff ha hk hc h).mp ⟨p,q,r,s,b⟩,b⟩
  · rintro ⟨i,h,l,e,f,m⟩
    obtain ⟨P,Q,R,s,E,F,M⟩ := (at_iff ha hk hc h).mpr l
    have hg := pos (c := c) ha hk
    obtain rfl := Nat.eq_of_mul_eq_mul_left hg (e.trans E.symm)
    obtain rfl := Nat.eq_of_mul_eq_mul_left hg (f.trans F.symm)
    obtain rfl := Nat.eq_of_mul_eq_mul_left hg (m.trans M.symm)
    exact ⟨s,i,h,e,f,m⟩

/-- Rational form of the spectrum, without requiring m/d to be reduced. -/
theorem rate_iff {a k c m d : Nat} (ha : 0 < a) (hk : 0 < k) (hc : 0 < c) (hd : 0 < d) :
    (d < 2*m ∧ ∃ p q r, Scores a k c p q r ∧
      d*p = m*(a*k) ∧ d*q = m*(k*c) ∧ d*r = m*(a*c)) ↔
    ∃ i, den a k c < 2*i ∧ i ≤ endpoint a k c ∧ m*den a k c = i*d := by
  have hg := pos (c := c) ha hk
  have hu := Nat.mul_pos ha hk
  constructor
  · rintro ⟨h,p,q,r,s,e,f,l⟩
    have b : Strict a k c p q r :=
      ⟨strict_half e h hu, equal_ratios hd e f, equal_ratios hd e l⟩
    obtain ⟨i,h',u,E,_,_⟩ := (spectrum_iff ha hk hc).mp ⟨s,b⟩
    refine ⟨i,h',u,Nat.eq_of_mul_eq_mul_right hu ?_⟩
    calc
      m*den a k c*(a*k) = den a k c*(m*(a*k)) := by ac_rfl
      _ = d*(den a k c*p) := by rw [← e]; ac_rfl
      _ = i*d*(a*k) := by rw [E]; ac_rfl
  · rintro ⟨i,h,u,w⟩
    obtain ⟨p,q,r,s,e,f,l⟩ := (at_iff ha hk hc h).mpr u
    have conv {x y : Nat} (v : den a k c*x = i*y) : d*x = m*y := by
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        den a k c*(d*x) = d*(den a k c*x) := by ac_rfl
        _ = i*d*y := by rw [v]; ac_rfl
        _ = den a k c*(m*y) := by rw [← w]; ac_rfl
    refine ⟨?_,p,q,r,s,conv e,conv f,conv l⟩
    have h' := Nat.mul_lt_mul_of_pos_right h hd
    rw [Nat.mul_assoc 2 i d, ← w, ← Nat.mul_assoc, Nat.mul_comm (den a k c) d] at h'
    exact Nat.lt_of_mul_lt_mul_right h'

end Dice.Lattice
end

section -- Interfaces

namespace Dice
open Face

/-- The literal maximum of the weakest score, including the two empty strict spectra. -/
theorem maximum_minimum {n : Nat} (hn : 0 < n) :
    (∃ p q r, Scores n n n p q r ∧ min p (min q r) = endpoint n) ∧
    ∀ p q r, Scores n n n p q r → min p (min q r) ≤ endpoint n := by
  by_cases large : 3 ≤ n
  · obtain ⟨⟨_,h⟩,u⟩ := endpoint_spec large
    exact ⟨⟨_,_,_,equal_scores.mp h,by simp⟩,u⟩
  have ceiling : ∀ p q r, Scores n n n p q r → 2*min p (min q r) ≤ n*n := by
    intro p q r sc
    apply Nat.le_of_not_lt
    intro bad
    have a := (maximin hn (Nat.le_of_lt bad)).mpr ⟨p,q,r,sc,by omega,by omega,by omega⟩
    exact spectrum_small_empty (by omega) ⟨bad,a⟩
  rcases (show n=1 ∨ n=2 by omega) with rfl | rfl
  · rw [show endpoint 1 = 0 by decide +kernel]
    exact ⟨⟨0,0,1,⟨[A,B,C],by decide⟩,by decide⟩,
      fun p q r sc => by have := ceiling p q r sc; omega⟩
  · rw [show endpoint 2 = 2 by decide +kernel]
    exact ⟨⟨2,2,2,⟨[A,B,C,C,B,A],by decide⟩,by decide⟩,
      fun p q r sc => by have := ceiling p q r sc; omega⟩

/-- The diagram consists of columns numbered from 1 through n. -/
theorem column_area {n : Nat} {z : Vec} (bz : Box n z) :
    ((List.range n).map (fun j => hi z (j+1))).sum = z.sum := by
  induction n generalizing z with
  | zero =>
    have b := sum_bound bz
    simp at b
    simp [b]
  | succ n ih =>
    have tail : ((List.range n).map ((fun j => hi z (j+1)) ∘ Nat.succ)).sum = (strip z).sum := by
      rw [← ih (strip_box bz)]
      congr 1
      apply List.map_congr_left
      intro j _
      exact hi_succ z (j+1)
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map,tail,hi_succ,
      hi_zero,strip_sum z,Nat.add_comm]

/-- Equation (6), both directions, with no majority restriction. -/
theorem diagram_iff {n w : Nat} :
    Feasible n w ↔ ∃ p q r, Scores n n n p q r ∧ w ≤ p ∧ w ≤ q ∧ w ≤ r := by
  constructor
  · rintro ⟨x,z,lx,lz,bx,bz,p,q,r⟩
    obtain ⟨s,ha,hb,hc,u,v,h⟩ :=
      Construct.interval bx bz (Transfer.lower_upper x z) (.refl)
    rw [lz] at v
    exact ⟨_,_,_,⟨s,ha.trans lx,hb,hc.trans lz,rfl,rfl,rfl⟩,by omega,by omega,by omega⟩
  · rintro ⟨p,q,r,⟨s,ha,hb,hc,hp,hq,hr⟩,l,m,u⟩
    obtain ⟨x,z,lx,lz,bx,bz,sx,sz,_,hi⟩ := extract_slots s
    rw [hb] at bx bz
    rw [hb,hc] at sz
    exact ⟨x,z,lx.trans ha,lz.trans hc,bx,bz,by omega,by omega,by omega⟩

/-- The two actual points on the diagram in Lemma 8, for the threshold k/t. -/
theorem average_chord {x z : Vec} {t k : Nat} (_dt : 0 < t)
    (hx : x.length*k < t*x.sum) (hy : x.length*k < t*upper x z) :
    (∃ a ∈ x, k < t*a ∧ k < t*hi z a) ∨
    (∃ a ∈ x, ∃ b ∈ x, t*a ≤ k ∧ k < t*b ∧ k < t*hi z a ∧ t*hi z b ≤ k ∧
      (k-t*a)*(k-t*hi z b) < (t*b-k)*(t*hi z a-k)) := by
  by_cases h : x.sum ≤ upper x z
  · exact pick_points (.refl) h hx
  · exact pick_points (Nat.le_of_lt (Nat.lt_of_not_ge h)) (.refl) hy

/-- The group size in (13) is the number of actual points at height at most K. -/
theorem line_totals (xs : List (Nat × Nat)) {n i j K : Nat} (hk : K ≤ n)
    (lines : ∀ p ∈ xs, p.2 ≤ n ∧ (K < p.2 → p.1+p.2 ≤ n+i) ∧
      (p.2 ≤ K → p.1+p.2 ≤ j+K)) :
    let r := xs.countP (fun p => decide (p.2 ≤ K))
    (xs.map Prod.snd).sum + r*(n-K) ≤ xs.length*n ∧
      (xs.map Prod.fst).sum + (xs.map Prod.snd).sum + r*(n+i) ≤
        xs.length*(n+i) + r*(j+K) := by
  dsimp only
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨⟨h,a,b⟩,tail⟩ := List.forall_mem_cons.mp lines
    obtain ⟨c,d⟩ := ih tail
    simp only [List.map_cons,List.sum_cons,List.countP_cons,decide_eq_true_eq,
      List.length_cons,Nat.succ_mul]
    by_cases small : p.2 ≤ K
    · simp only [small,ite_true,Nat.succ_mul]
      have := b small
      omega
    · simp only [small,ite_false,Nat.add_zero]
      have := a (by omega)
      omega

theorem count_step {n k i j H K s : Nat} {xs : List (Nat × Nat)}
    (len : xs.length = n) (hk : K ≤ n) (sx : n*k < (xs.map Prod.fst).sum)
    (sy : n*k < (xs.map Prod.snd).sum)
    (extra : ∀ p ∈ xs, p.1 ≤ n ∧ p.2 ≤ n ∧
       i*H+(j-i)*K + (p.1-i)*(p.2-K)+(p.1-j)*p.2 < n*(n-k))
    (budget : s+1+(i*H+(j-i)*K)=n*(n-k)) (hs : s+1+K ≤ n) (hm : s+(n-j) ≤ K) :
    let r := xs.countP (fun p => decide (p.2 ≤ K))
    let total := (xs.map Prod.fst).sum + (xs.map Prod.snd).sum
    r*(n-K) < n*(n-k) ∧ 2*(n*k)+2 ≤ total ∧
      total + r*(n+i) ≤ n*(n+i)+r*(j+K) := by
  have h := line_totals xs (i:=i) (j:=j) hk (by
    intro p hp
    obtain ⟨x,y,d⟩ := extra p hp
    exact ⟨y,point_lines x y (s:=s) (by omega) hs hm⟩)
  dsimp only at h ⊢
  rw [len] at h
  rw [Nat.mul_sub n n k]
  omega


theorem all_pairs (x y : Face) (s : Word) :
    wins x y s + wins y x s + (if x=y then s.count x else 0) =
      s.count x * s.count y := by
  induction s with
  | nil => simp [wins]
  | cons a s ih =>
    simp only [wins,List.count_cons,beq_iff_eq]
    by_cases he : x=y
    · subst y
      by_cases hx : a=x <;> simp [hx] at ih ⊢ <;> grind
    · by_cases hx : a=x <;> by_cases hy : a=y <;>
        simp [he,hx,hy] at ih ⊢ <;> grind

/-- The three cyclic scores determine every scattered pair count
once the multiplicities are fixed. -/
theorem scattered_pairs {a b c p q r : Nat} {u v : Word}
    (hu : u.count A=a ∧ u.count B=b ∧ u.count C=c ∧
      wins A B u=p ∧ wins B C u=q ∧ wins C A u=r)
    (hv : v.count A=a ∧ v.count B=b ∧ v.count C=c ∧
      wins A B v=p ∧ wins B C v=q ∧ wins C A v=r) (x y : Face) :
    wins x y u = wins x y v := by
  have h := all_pairs x y u
  have g := all_pairs x y v
  obtain ⟨ua,ub,uc,up,uq,ur⟩ := hu
  obtain ⟨va,vb,vc,vp,vq,vr⟩ := hv
  cases x <;> cases y <;> simp_all <;> omega

theorem displayed_words :
    Realizes 3 5 [A,C,B,B,A,C,C,B,A] ∧
    Realizes 4 9 [A,B,A,C,C,C,B,B,B,A,C,A] ∧
    Realizes 6 21 [A,A,C,C,C,B,B,B,A,C,B,B,B,A,A,A,C,C] := by
  unfold Realizes
  decide +kernel

end Dice
end

section -- Prefix

namespace Dice
open Face

/-- Increment a feasible score, leaving the empty set encoded by zero. -/
def extendScore (c v : Nat) := if v = 0 then 0 else v+c

/-- One plus the maximum C-over-A score with the two other scores fixed.
Zero means no such word exists. The three nonempty branches classify the
smallest label, so only the suffix contributes to the recursive state. -/
def best (a k c p q : Nat) : Nat :=
  max (if a+k+c = 0 ∧ p = 0 ∧ q = 0 then 1 else 0)
    (max (if 0 < a then extendScore c (best (a-1) k c p q) else 0)
      (max (if 0 < k ∧ a ≤ p then best a (k-1) c (p-a) q else 0)
           (if 0 < c ∧ k ≤ q then best a k (c-1) p (q-k) else 0)))
termination_by a+k+c
decreasing_by all_goals omega

def reached (a k c p q r : Nat) : Prop :=
  ∃ R, Scores a k c p q R ∧ r ≤ R

theorem reached_step (a k c p q r : Nat) :
    reached a k c p q r ↔
      ((a+k+c = 0 ∧ p = 0 ∧ q = 0) ∧ r < 1) ∨
      (0 < a ∧ reached (a-1) k c p q (r-c)) ∨
      ((0 < k ∧ a ≤ p) ∧ reached a (k-1) c (p-a) q r) ∨
      ((0 < c ∧ k ≤ q) ∧ reached a k (c-1) p (q-k) r) := by
  constructor
  · rintro ⟨R, ⟨w, ha, hk, hc, hp, hq, hR⟩, hr⟩
    cases w with
    | nil =>
      simp [wins] at ha hk hc hp hq hR
      exact Or.inl (by omega)
    | cons d w =>
      cases d <;> simp [wins] at ha hk hc hp hq hR
      · refine Or.inr (Or.inl ⟨by omega, wins C A w, ⟨w, ?_, hk, hc, hp, hq, rfl⟩, ?_⟩) <;> omega
      · refine Or.inr (Or.inr (Or.inl
          ⟨by omega, R, ⟨w, ha, ?_, hc, ?_, hq, hR⟩, hr⟩)) <;> omega
      · refine Or.inr (Or.inr (Or.inr
          ⟨by omega, R, ⟨w, ha, hk, ?_, hp, ?_, hR⟩, hr⟩)) <;> omega
  · rintro (h | ⟨ha, R, ⟨w, wa, wk, wc, wp, wq, wR⟩, hr⟩ |
        ⟨hk, R, ⟨w, wa, wk, wc, wp, wq, wR⟩, hr⟩ |
        ⟨hc, R, ⟨w, wa, wk, wc, wp, wq, wR⟩, hr⟩)
    · exact ⟨0, ⟨[], by simp; omega, by simp; omega, by simp; omega,
        by simp [wins]; omega, by simp [wins]; omega, rfl⟩, by omega⟩
    · refine ⟨c+R, ⟨A :: w, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩ <;>
        simp [wins, wa, wk, wc, wp, wq, wR] <;> omega
    · refine ⟨R, ⟨B :: w, ?_, ?_, ?_, ?_, ?_, ?_⟩, hr⟩ <;>
        simp [wins, wa, wk, wc, wp, wq, wR] <;> omega
    · refine ⟨R, ⟨C :: w, ?_, ?_, ?_, ?_, ?_, ?_⟩, hr⟩ <;>
        simp [wins, wa, wk, wc, wp, wq, wR] <;> omega

theorem lt_maximum (r i j : Nat) : r < max i j ↔ r < i ∨ r < j := by omega

theorem lt_guard (r v : Nat) (P : Prop) [Decidable P] :
    r < (if P then v else 0) ↔ P ∧ r < v := by
  split <;> simp_all

theorem lt_extend (r c v : Nat) : r < extendScore c v ↔ r-c < v := by
  unfold extendScore
  split <;> omega

theorem best_spec {a k c p q r : Nat} :
    r < best a k c p q ↔ ∃ R, Scores a k c p q R ∧ r ≤ R := by
  change r < best a k c p q ↔ reached a k c p q r
  rw [best, reached_step]
  simp only [lt_maximum, lt_guard, lt_extend]
  refine or_congr Iff.rfl (or_congr (and_congr_right fun ha => ?_)
    (or_congr (and_congr_right fun hk => ?_) (and_congr_right fun hc => ?_)))
  · exact best_spec
  · exact best_spec
  · exact best_spec
termination_by a+k+c
decreasing_by all_goals omega

theorem wins_snoc (x y d : Face) (w : Word) :
    wins x y (w ++ [d]) = wins x y w + if d = x then w.count y else 0 := by
  induction w with
  | nil => simp [wins]
  | cons e w ih =>
    simp only [List.cons_append, wins, List.count_cons, List.count_append,
      List.count_nil, ih, beq_iff_eq]
    split <;> split <;> omega

theorem reverse_count {x y : Face} (h : x ≠ y) (w : Word) :
    wins x y w + wins x y w.reverse = w.count x * w.count y := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    simp only [wins, List.reverse_cons, wins_snoc, List.count_reverse, List.count_cons,
      beq_iff_eq]
    by_cases hx : d = x
    · subst d
      simp only [h, ite_false, ite_true, Nat.add_zero, Nat.succ_mul]
      omega
    · by_cases hy : d = y
      · simp only [Ne.symm h, hy, ite_false, ite_true, Nat.add_zero, Nat.mul_succ]
        omega
      · simp [hx, hy, ih]

/-- Reversing the entire label order complements each of the three scores. -/
theorem scores_reverse {a k c p q r : Nat} (h : Scores a k c p q r) :
    Scores a k c (a*k-p) (k*c-q) (a*c-r) := by
  obtain ⟨w, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  have hp := reverse_count (show A ≠ B by decide) w
  have hq := reverse_count (show B ≠ C by decide) w
  have hr := reverse_count (show C ≠ A by decide) w
  rw [Nat.mul_comm] at hr
  exact ⟨w.reverse, List.count_reverse, List.count_reverse, List.count_reverse,
    by omega, by omega, by omega⟩

/-- A score is feasible precisely when it is no higher than the upper
endpoint and its complement is no higher than the reversed upper endpoint. -/
theorem scores_best_iff {a k c p q r : Nat}
    (hp : p ≤ a*k) (hq : q ≤ k*c) (hr : r ≤ a*c) :
    Scores a k c p q r ↔
      r < best a k c p q ∧ a*c-r < best a k c (a*k-p) (k*c-q) := by
  rw [best_spec, best_spec]
  constructor
  · exact fun h => ⟨⟨r, h, .refl⟩, ⟨a*c-r, scores_reverse h, .refl⟩⟩
  · rintro ⟨⟨R, hR, high⟩, ⟨S, hS, low⟩⟩
    have rev := scores_reverse hS
    rw [Nat.sub_sub_self hp, Nat.sub_sub_self hq] at rev
    exact fibre_interval rev hR (by omega) high

end Dice
end

section -- Trace

namespace Dice.Trace
open Face

/-- Validity and the two bounds in (15), including zero face counts. -/
def fits (a b c p q r : Nat) : Bool :=
  decide (p ≤ a*b ∧ q ≤ b*c ∧ r ≤ a*c ∧ r < best a b c p q ∧
    a*c-r < best a b c (a*b-p) (b*c-q))

theorem fits_iff {a b c p q r : Nat} : fits a b c p q r = true ↔ Scores a b c p q r := by
  simp only [fits,decide_eq_true_eq]
  constructor
  · rintro ⟨hp,hq,hr,h⟩
    exact (scores_best_iff hp hq hr).mpr h
  · intro h
    have bounds : p ≤ a*b ∧ q ≤ b*c ∧ r ≤ a*c := by
      obtain ⟨s,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
      obtain ⟨x,z,lx,lz,bx,_,sx,sz,_,u⟩ := extract_slots s
      have dp := sum_bound bx
      have dr := complement z x
      rw [lx,sx] at dp
      rw [lz,lx,Nat.mul_comm] at dr
      omega
    obtain ⟨hp,hq,hr⟩ := bounds
    exact ⟨hp,hq,hr,(scores_best_iff hp hq hr).mp h⟩

/-- Every successful test permits a first letter and each allowed letter is safe. -/
theorem first_iff {a b c p q r : Nat} (len : 0 < a+b+c) :
    fits a b c p q r = true ↔
    (0 < a ∧ c ≤ r ∧ fits (a-1) b c p q (r-c) = true) ∨
    (0 < b ∧ a ≤ p ∧ fits a (b-1) c (p-a) q r = true) ∨
    (0 < c ∧ b ≤ q ∧ fits a b (c-1) p (q-b) r = true) := by
  simp only [fits_iff]
  constructor
  · rintro ⟨w,ha,hb,hc,hp,hq,hr⟩
    cases w with
    | nil => simp at ha hb hc; omega
    | cons d w =>
      cases d <;> simp [wins] at ha hb hc hp hq hr
      · exact .inl ⟨by omega,by omega,w,by omega,hb,hc,hp,hq,by omega⟩
      · exact .inr (.inl ⟨by omega,by omega,w,ha,by omega,hc,by omega,hq,hr⟩)
      · exact .inr (.inr ⟨by omega,by omega,w,ha,hb,by omega,hp,by omega,hr⟩)
  · rintro (⟨_,_,w,ha,hb,hc,hp,hq,hr⟩|⟨_,_,w,ha,hb,hc,hp,hq,hr⟩|⟨_,_,w,ha,hb,hc,hp,hq,hr⟩)
    · refine ⟨A::w,?_⟩
      simp [wins,ha,hb,hc,hp,hq,hr]; omega
    · refine ⟨B::w,?_⟩
      simp [wins,ha,hb,hc,hp,hq,hr]; omega
    · refine ⟨C::w,?_⟩
      simp [wins,ha,hb,hc,hp,hq,hr]; omega

/-- Break ties in alphabetic order. On a feasible input the third
branch is forced when the first two have failed. -/
def recover : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Word
  | 0, _, _, _, _, _, _ => []
  | m+1, a, b, c, p, q, r =>
    if 0 < a ∧ c ≤ r ∧ fits (a-1) b c p q (r-c) = true then
      A :: recover m (a-1) b c p q (r-c)
    else if 0 < b ∧ a ≤ p ∧ fits a (b-1) c (p-a) q r = true then
      B :: recover m a (b-1) c (p-a) q r
    else C :: recover m a b (c-1) p (q-b) r

theorem recover_spec {m a b c p q r : Nat} (len : a+b+c = m)
    (h : fits a b c p q r = true) :
    let w := recover m a b c p q r
    w.length = m ∧ w.count A = a ∧ w.count B = b ∧ w.count C = c ∧
    wins A B w = p ∧ wins B C w = q ∧ wins C A w = r := by
  induction m generalizing a b c p q r with
  | zero =>
    simp only [fits,decide_eq_true_eq] at h
    obtain ⟨hp,hq,hr,_⟩ := h
    have aa : a = 0 := by omega
    have bb : b = 0 := by omega
    have cc : c = 0 := by omega
    simp [aa,bb,cc] at hp hq hr
    simp [recover,wins,aa,bb,cc,hp,hq,hr]
  | succ m ih =>
    have f := (first_iff (by omega)).mp h
    dsimp only
    rw [recover]
    split
    · next ha =>
      obtain ⟨l,u,v,w,x,y,z⟩ := ih (by omega) ha.2.2
      simp [wins,l,u,v,w,x,y,z]
      omega
    · next ha =>
      split
      · next hb =>
        obtain ⟨l,u,v,w,x,y,z⟩ := ih (by omega) hb.2.2
        simp [wins,l,u,v,w,x,y,z]
        omega
      · next hb =>
        have hc := (f.resolve_left ha).resolve_left hb
        obtain ⟨l,u,v,w,x,y,z⟩ := ih (by omega) hc.2.2
        simp [wins,l,u,v,w,x,y,z]
        omega

/-- The threshold form of (3) using only the largest third score
at each valid p,q. No strictness or nonemptiness hypothesis is needed. -/
theorem endpoint_table {a b c i : Nat} :
    i ≤ Lattice.endpoint a b c ↔
    i ≤ Lattice.den a b c ∧ ∃ p ≤ a*b, ∃ q ≤ b*c, ∃ r,
      best a b c p q = r+1 ∧
      i*(a*b) ≤ Lattice.den a b c * p ∧ i*(b*c) ≤ Lattice.den a b c * q ∧
      i*(a*c) ≤ Lattice.den a b c * r := by
  rw [Lattice.endpoint_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,q,r,h,hp,hq,hr⟩
    have ok := fits_iff.mpr h
    simp only [fits,decide_eq_true_eq] at ok
    exact ⟨p,ok.1,q,ok.2.1,best a b c p q-1,by omega,hp,hq,
      Nat.le_trans hr (Nat.mul_le_mul_left _ (by omega))⟩
  · rintro ⟨p,_,q,_,r,h,hp,hq,hr⟩
    obtain ⟨R,s,l⟩ := best_spec.mp (show r < best a b c p q by omega)
    exact ⟨p,q,R,s,hp,hq,Nat.le_trans hr (Nat.mul_le_mul_left _ l)⟩

end Dice.Trace
end

section -- Work

namespace Dice.Work

/-- A table read or write at a tuple of five word indices costs one.
Charge one per arithmetic operation, comparison, Boolean operation and maximum.
The two components below are the encoded result and the charge.
The fixed part covers the empty-word test (eight), three maxima and one store.
An active A branch can use one decrement, one read, a zero test and an addition.
The other branches can use two decrements and one read each. -/
def cell (t : Nat → Nat → Nat → Nat → Nat → Nat) (a b c p q : Nat) : Nat × Nat :=
  let base := if a+b+c = 0 ∧ p = 0 ∧ q = 0 then 1 else 0
  let x := if 0 < a then
    let v := t (a-1) b c p q
    (if v = 0 then 0 else v+c, 5)
    else (0,1)
  let y := if 0 < b ∧ a ≤ p then (t a (b-1) c (p-a) q, 6) else (0,3)
  let z := if 0 < c ∧ b ≤ q then (t a b (c-1) p (q-b), 6) else (0,3)
  (max base (max x.1 (max y.1 z.1)), 12+x.2+y.2+z.2)

theorem cell_charge (t : Nat → Nat → Nat → Nat → Nat → Nat) (a b c p q : Nat) :
    (cell t a b c p q).2 ≤ 29 := by
  simp only [cell]
  by_cases hA : 0 < a <;> by_cases hB : 0 < b ∧ a ≤ p <;> by_cases hC : 0 < c ∧ b ≤ q <;>
    simp [hA,hB,hC]

/-- Induction invariant for evaluation in increasing total length.
Only earlier in-range table entries may be used to justify this cell. -/
theorem cell_sound (t : Nat → Nat → Nat → Nat → Nat → Nat)
    {N a b c p q : Nat} (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N)
    (hp : p ≤ N*N) (hq : q ≤ N*N)
    (prev : ∀ x y z i j, x ≤ N → y ≤ N → z ≤ N → i ≤ N*N → j ≤ N*N →
      x+y+z < a+b+c → t x y z i j = best x y z i j) :
    (cell t a b c p q).1 = best a b c p q := by
  have x (h : 0 < a) := prev (a-1) b c p q (by omega) hb hc hp hq (by omega)
  have y (h : 0 < b) := prev a (b-1) c (p-a) q ha (by omega) hc (by omega) hq (by omega)
  have z (h : 0 < c) := prev a b (c-1) p (q-b) ha hb (by omega) hp (by omega) (by omega)
  rw [best]
  by_cases hA : 0 < a <;> by_cases hB : 0 < b ∧ a ≤ p <;> by_cases hC : 0 < c ∧ b ≤ q <;>
    simp only [cell,hA,hB,hC,ite_true,ite_false] <;>
    first | rfl | skip
  all_goals
    try rw [x hA]
    try rw [y hB.1]
    try rw [z hC.1]
    rfl

/-- The sentinel for an impossible state is zero and finite scores use a one-unit offset. -/
theorem stored {a b c p q : Nat} : best a b c p q ≤ a*c+1 := by
  apply Nat.le_of_not_lt
  intro gt
  obtain ⟨r,⟨w,hA,_,hC,_,_,hr⟩,large⟩ := best_spec.mp gt
  obtain ⟨x,z,lx,lz,_,_,_,_,_,bound⟩ := extract_slots w
  have cmp := complement z x
  rw [lx,lz,hA,hC,Nat.mul_comm c] at cmp
  omega

theorem word_bits {a b c p q N : Nat} (ha : a ≤ N) (hc : c ≤ N) :
    best a b c p q < 2^(2*((N+2).log2+1)) := by
  have h := Nat.mul_le_mul ha hc
  have z := stored (a:=a) (b:=b) (c:=c) (p:=p) (q:=q)
  have s := Nat.mul_self_lt_mul_self (Nat.lt_log2_self (n:=N+2))
  rw [Nat.mul_comm 2, Nat.pow_mul, Nat.pow_two]
  have : N*N+1 ≤ (N+2)*(N+2) := by grind
  omega

theorem grid_index {g i u : Nat} (d : g ∣ u) (hi : i ≤ g) :
    i*(u/g) ≤ u ∧ g*(i*(u/g)) = i*u := by
  have h := Nat.mul_div_cancel' d
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul_right _ hi) (Nat.le_of_eq h)
  · rw [Nat.mul_left_comm, h]

/-- A strict grid query reads an in-range entry and tests the requested score exactly.
Its divisor can be any positive common divisor, in particular the gcd. -/
theorem grid_test {N a b c g i : Nat}
    (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N)
    (d₁ : g ∣ a*b) (d₂ : g ∣ b*c) (d₃ : g ∣ a*c) (h : g < 2*i) (hi : i ≤ g) :
    let p := i*(a*b/g)
    let q := i*(b*c/g)
    let r := i*(a*c/g)
    p ≤ N*N ∧ q ≤ N*N ∧ r ≤ N*N ∧ (r < best a b c p q ↔ Scores a b c p q r) := by
  let p := i*(a*b/g)
  let q := i*(b*c/g)
  let r := i*(a*c/g)
  have strict {u : Nat} (hu : 0 < u) (d : g ∣ u) : u < 2*(i*(u/g)) := by
    have v := Nat.mul_lt_mul_of_pos_right h hu
    have eq := (grid_index d hi).2
    rw [Nat.mul_assoc, ← eq, Nat.mul_left_comm] at v
    exact Nat.lt_of_mul_lt_mul_left v
  have s₁ : a*b < 2*p := strict (Nat.mul_pos ap bp) d₁
  have s₂ : b*c < 2*q := strict (Nat.mul_pos bp cp) d₂
  have s₃ : a*c < 2*r := strict (Nat.mul_pos ap cp) d₃
  refine ⟨Nat.le_trans (grid_index d₁ hi).1 (Nat.mul_le_mul ha hb),
          Nat.le_trans (grid_index d₂ hi).1 (Nat.mul_le_mul hb hc),
          Nat.le_trans (grid_index d₃ hi).1 (Nat.mul_le_mul ha hc), ?_⟩
  have avg : a*(b*c-q) ≤ c*p := by
    have h₁ := Nat.mul_lt_mul_of_pos_left s₁ cp
    have h₂ := Nat.mul_lt_mul_of_pos_left s₂ ap
    rw [Nat.mul_sub]
    grind
  change r < best a b c p q ↔ Scores a b c p q r
  rw [best_spec]
  constructor
  · rintro ⟨R,hR,l⟩
    exact down_closed ap cp avg (by omega) .refl .refl l hR
  · intro hR
    exact ⟨r,hR,.refl⟩

/-- Sum of charges for one loop running from zero up to, but excluding, its limit. -/
def bill (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => bill f n + f n

theorem bill_bound {f : Nat → Nat} {k : Nat} (n : Nat) (h : ∀ i, f i ≤ k) :
    bill f n ≤ n*k := by
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    rw [bill,Nat.succ_mul]
    exact Nat.add_le_add ih (h n)

/-- Charge the rectangular table once. The expression sums over its five
indices independently of the evaluation order. A grid scan with g supplied
costs at most twelve operations per index (three products, three divisions,
three further products, a read, a comparison and an output). -/
def budget (N g : Nat) : Nat :=
  bill (fun a => bill (fun b => bill (fun c => bill (fun p => bill
    (fun q => (cell best a b c p q).2) (N*N+1)) (N*N+1)) (N+1)) (N+1)) (N+1) + 12*g

theorem total {N a b g : Nat} (ap : 0 < a) (bp : 0 < b) (ha : a ≤ N) (hb : b ≤ N)
    (d : g ∣ a*b) :
    g ≤ N*N ∧ budget N g ≤ 940*N^7 := by
  have small := Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos ap bp) d) (Nat.mul_le_mul ha hb)
  have pos : 1 ≤ N := by omega
  have sq : N ≤ N*N := by simpa using Nat.mul_le_mul_left N pos
  have cap := bill_bound (N+1) (fun a => bill_bound (N+1) (fun b =>
    bill_bound (N+1) (fun c => bill_bound (N*N+1) (fun p =>
      bill_bound (N*N+1) (fun q => cell_charge best a b c p q)))))
  have tab : (N+1)*((N+1)*((N+1)*((N*N+1)*((N*N+1)*29)))) ≤ 928*N^7 := by
    have h₁ := Nat.pow_le_pow_left (show N+1 ≤ 2*N by omega) 3
    have h₂ := Nat.pow_le_pow_left (show N*N+1 ≤ 2*(N*N) by omega) 2
    have e := Nat.mul_le_mul_right 29 (Nat.mul_le_mul h₁ h₂)
    simp only [Nat.pow_succ,Nat.pow_zero] at e ⊢
    grind
  have upper : N*N ≤ N^7 := by
    rw [← Nat.pow_two]
    exact Nat.pow_le_pow_right pos (by decide)
  exact ⟨small,by unfold budget;omega⟩

end Dice.Work
end

section -- Shape

namespace Dice

/-- A width only one or two units above k already costs too much. -/
theorem short_chord {n k i j H K : Nat}
    (hl : 30 ≤ n-k) (hg : 3*(n-k) < 2*k)
    (h1 : i ≤ k) (h2 : k < j) (h3 : j ≤ H) (h4 : K ≤ k) (h5 : H ≤ n)
    (h7 : (k-i)*(k-K) < (j-k)*(H-k))
    (cost : i*H+(j-i)*K + 2 < k*k+k) : 3 ≤ j-k := by
  have small : i < k := by
    have lower := Nat.mul_le_mul_left k (show k+1 ≤ H by omega)
    rw [Nat.mul_succ] at lower
    by_cases hi : i = k
    · subst i
      omega
    · omega
  have rect : j*K ≤ i*H+(j-i)*K := by
    have side := Nat.mul_le_mul_left i (show K ≤ H by omega)
    have join : j*K = i*K+(j-i)*K := by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    omega
  have pos : 1 ≤ k-K := by
    by_cases eq : K = k
    · subst K
      have lower := Nat.mul_le_mul_right k h2
      rw [Nat.succ_mul] at lower
      omega
    · omega
  apply Nat.le_of_not_lt
  intro narrow
  have bound := Nat.mul_le_mul (show j-k ≤ 2 by omega) (show H-k ≤ n-k by omega)
  by_cases first : i ≤ 5
  · have v : k-K = 1 := by
      by_cases large : 2 ≤ k-K
      · have lower := Nat.mul_le_mul_left (k-i) large
        omega
      · omega
    rw [v, Nat.mul_one] at h7
    have d : j = k+2 := by
      by_cases one : j-k = 1
      · rw [one,Nat.one_mul] at h7
        omega
      · omega
    have eq : j*K + 2 = k*k+k := by
      have : K+1 = k := by omega
      grind
    omega
  · have one := Nat.mul_le_mul_right (k-K) (show 1 ≤ k-i by omega)
    rw [Nat.one_mul] at one
    have cap := Nat.mul_le_mul_right (H-k) (show j-k ≤ 2 by omega)
    have d := Nat.mul_le_mul_right (k-K) (show j-k ≤ 2 by omega)
    have low := Nat.mul_le_mul_right (H-k) (show 6 ≤ i by omega)
    have low' := Nat.mul_le_mul_right k (show 1 ≤ j-k by omega)
    rw [Nat.one_mul] at low'
    have id : i*H+(j-i)*K + (k-i)*(k-K) + (j-k)*(k-K) =
        k*k + (j-k)*k + i*(H-k) := by
      have : k-K+K = k := by omega
      have : k-i+i = k := by omega
      have : j-k+k = j := by omega
      have : H-k+k = H := by omega
      have : j-i+i = j := by omega
      grind
    omega

/-- Between the two ends the two-step area excludes a chord. -/
theorem end_chord {n k S i j H K : Nat}
    (hl : 30 ≤ n-k) (hg : 3*(n-k) < 2*k) (hu : 8*k < 13*(n-k))
    (he : n*(n-k) = k*k+S) (hs : S+2 ≤ k)
    (h1 : i ≤ k) (h2 : k < j) (h3 : j ≤ H) (h4 : K ≤ k) (h5 : H ≤ n)
    (h7 : (k-i)*(k-K) < (j-k)*(H-k))
    (cost : i*H+(j-i)*K < n*(n-k)) : n-j ≤ 4 := by
  have hd := short_chord hl hg h1 h2 h3 h4 h5 h7 (by omega)
  have chord := chord_area h1 h2 (by omega) h4 (show j ≤ n by omega) h5 h7
  simp only [Nat.min_eq_left (show j-k ≤ H-k by omega)] at chord
  have cap := Nat.mul_le_mul_left k (Nat.le_of_lt cost)
  let l := n-k
  let d := j-k
  let m := n-j
  have dm : d+m = l := by omega
  have en : n = k+l := by omega
  have split : n*l = k*k+S := he
  have id : d*(l*m) + (k*(n*l) + d*(l*(k+d))) =
      k*(k*k) + d*(k*k) + (k+d)*S := by grind
  change k*(k*k) + d*(k*k) < k*(i*H+(j-i)*K) + d*(l*(k+d)) at chord
  change k*(i*H+(j-i)*K) ≤ k*(n*l) at cap
  have small : d*(l*m) < (k+d)*S := by omega
  have mul := Nat.mul_lt_mul_of_pos_left small (show 0 < 64 by decide)
  have top := Nat.mul_le_mul (show 8*(k+d) ≤ 13*l+8*d by omega)
    (show 8*S ≤ 13*l-16 by omega)
  have range : 64*(d*m)+208 < 169*l+104*d := by
    apply Nat.lt_of_mul_lt_mul_left (a := l)
    have poly : (13*l+8*d)*(13*l-16) + 208*l + 128*d = l*(169*l+104*d) := by
      have : 13*l-16+16 = 13*l := by omega
      grind
    calc
      l*(64*(d*m)+208) = 64*(d*(l*m))+208*l := by grind
      _ < 64*((k+d)*S)+208*l := by omega
      _ = 8*(k+d)*(8*S)+208*l := by grind
      _ ≤ (13*l+8*d)*(13*l-16)+208*l+128*d := by omega
      _ = l*(169*l+104*d) := poly
  change 3 ≤ d at hd
  change m ≤ 4
  apply Nat.le_of_not_lt
  intro wide
  have poly : 64*(d*m)+960 = 320*d+192*m+64*((d-3)*(m-5)) := by
    have : d-3+3 = d := by omega
    have : m-5+5 = m := by omega
    grind
  omega

/-- At the wide end a chord must have full height.
Its other two coordinates then add up to l or l+1. -/
theorem chord_height {n k S i j H K : Nat}
    (hl : 30 ≤ n-k) (hu : 8*k < 13*(n-k))
    (he : n*(n-k) = k*k+S) (hs : S+2 ≤ k)
    (h1 : i ≤ k) (h2 : k < j) (h3 : j ≤ H) (h4 : K ≤ k) (h5 : H ≤ n)
    (h7 : (k-i)*(k-K) < (j-k)*(H-k))
    (cost : i*H+(j-i)*K < n*(n-k)) (hw : n-j ≤ 4) :
    H=n ∧ ∃ p, i+K=n-k+p ∧ p ≤ 1 ∧ n*p < (i+(n-j))*K ∧
      i*K+(n-k)*(n-j) < k*p+S := by
  let l := n-k
  let m := n-j
  let e := n-H
  have en : n = k+l := by omega
  have em : j+m = n := by omega
  have ee : H+e = n := by omega
  have el : e ≤ m := by omega
  have ml : m ≤ l := by omega
  change n*l = k*k+S at he
  change i*H+(j-i)*K < n*l at cost
  have chord : k*l + i*K + l*m + l*e < k*(i+K) + S + m*e := by
    have id : k*k+i*K = (k-i)*(k-K)+k*(i+K) := by
      have : k-i+i = k := by omega
      have : k-K+K = k := by omega
      grind
    have ext : (j-k)*(H-k) + l*m + l*e = l*l+m*e := by
      have : j-k+m = l := by omega
      have : H-k+e = l := by omega
      grind
    have split : n*l = k*l+l*l := by rw [en, Nat.add_mul]
    omega
  have emul := Nat.mul_le_mul_right e ml
  have sum : l ≤ i+K := by
    by_cases low : i+K < l
    · have := Nat.mul_le_mul_left k low
      rw [Nat.mul_succ] at this
      omega
    · omega
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le sum
  have area : n*p < i*K + e*i + m*K := by
    have id : n*(i+K) = i*H + (j-i)*K + i*K + e*i + m*K := by
      have : j-i+i = j := by omega
      grind
    rw [hp,Nat.mul_add] at id
    omega
  rw [hp,Nat.mul_add] at chord
  have cap : (l-m)*(p+e) < S := by
    have cmp := Nat.mul_le_mul_right i el
    have id : m*i+m*K = m*l+m*p := by rw [← Nat.mul_add,hp,Nat.mul_add]
    have id' : (l-m)*(p+e)+m*p+m*e = l*p+l*e := by
      have : l-m+m = l := by omega
      grind
    rw [en,Nat.add_mul] at area
    rw [Nat.mul_comm m l] at id
    omega
  have range : p+e ≤ 1 := by
    by_cases high : 2 ≤ p+e
    · have := Nat.mul_le_mul_left (l-m) high
      omega
    · omega
  have zero : e = 0 := by
    by_cases high : 1 ≤ e
    · have ep : p = 0 := by omega
      have eq : e = 1 := by omega
      rw [ep,eq,Nat.mul_zero,Nat.mul_one,Nat.mul_one] at chord
      have := Nat.mul_le_mul_left l (show 1 ≤ m by omega)
      rw [Nat.mul_one] at this
      omega
    · omega
  rw [zero,Nat.zero_mul,Nat.add_zero] at area
  rw [zero,Nat.mul_zero,Nat.mul_zero] at chord
  exact ⟨by omega,p,hp,by omega,by rw [Nat.add_mul]; exact area,by change i*K+l*m < _; omega⟩

/-- Once the chord is oriented, only small left coordinates are possible. -/
theorem small_left {l m k S i K p : Nat}
    (hl : 30 ≤ l) (hg : 3*l < 2*k) (hu : 8*k < 13*l) (hs : S+2 ≤ k)
    (hw : m ≤ 4) (ht : m = 0 → i ≤ K)
    (sum : i+K=l+p) (hp : p ≤ 1)
    (area : (k+l)*p < (i+m)*K) (chord : i*K+l*m < k*p+S) : i ≤ 3 := by
  have pk := Nat.mul_le_mul_left k hp
  rw [Nat.mul_one] at pk
  apply Nat.le_of_not_lt
  intro big
  have small : K ≤ 3 := by
    apply Nat.le_of_not_lt
    intro big'
    have id : i*K+16 = 4*(i+K)+(i-4)*(K-4) := by
      have : i-4+4 = i := by omega
      have : K-4+4 = K := by omega
      grind
    omega
  have m1 : 1 ≤ m := by
    by_cases z : m = 0
    · have := ht z
      omega
    · omega
  have ml := Nat.mul_le_mul_left l m1
  rw [Nat.mul_one] at ml
  by_cases first : p = 0
  · have positive : 1 ≤ K := by
      by_cases z : K = 0
      · rw [z,Nat.mul_zero] at area
        omega
      · omega
    have lower := Nat.mul_le_mul_left i positive
    rw [Nat.mul_one] at lower
    rw [first,Nat.mul_zero] at chord
    omega
  · rw [show p = 1 by omega,Nat.mul_one] at area
    by_cases low : K ≤ 2
    · have := Nat.mul_le_mul_left (i+m) low
      omega
    · rw [show K = 3 by omega] at chord
      omega

theorem shape_sorted {n k S i j H K : Nat}
    (hl : 30 ≤ n-k) (hg : 3*(n-k) < 2*k) (hu : 8*k < 13*(n-k))
    (he : n*(n-k) = k*k+S) (hs : S+2 ≤ k)
    (h1 : i ≤ k) (h2 : k < j) (h3 : j ≤ H) (h4 : K ≤ k) (h5 : H ≤ n)
    (h7 : (k-i)*(k-K) < (j-k)*(H-k)) (cost : i*H+(j-i)*K < n*(n-k))
    (ht : j = H → i ≤ K) :
    H=n ∧ ((i+K=n-k ∧ i+(n-j)=1) ∨ (i+K=n-k+1 ∧ i+(n-j)=3)) := by
  have hw := end_chord hl hg hu he hs h1 h2 h3 h4 h5 h7 cost
  obtain ⟨eq,p,sum,hp,area,chord⟩ := chord_height hl hu he hs h1 h2 h3 h4 h5 h7 cost hw
  have ar : (k+(n-k))*p < (i+(n-j))*K := by rw [Nat.add_sub_of_le (by omega)]; exact area
  have small := small_left hl hg hu hs hw (fun h => ht (by omega)) sum hp ar chord
  have rel : (n-k)*(i+(n-j)) + i*p = i*K+(n-k)*(n-j)+i*i := by grind
  have sq := Nat.mul_le_mul small small
  refine ⟨eq,?_⟩
  by_cases z : p = 0
  · rw [z,Nat.mul_zero] at chord area
    have lo : 1 ≤ i+(n-j) := by
      by_cases no : i+(n-j) = 0
      · rw [no,Nat.zero_mul] at area
        omega
      · omega
    have hi : i+(n-j) < 2 := by
      apply Nat.lt_of_not_ge
      intro big
      have := Nat.mul_le_mul_left (n-k) big
      omega
    omega
  · have one : p = 1 := by omega
    rw [one,Nat.mul_one] at chord area
    have lo : 2 < i+(n-j) := by
      apply Nat.lt_of_not_ge
      intro low
      have := Nat.mul_le_mul_right K low
      omega
    have hi : i+(n-j) < 4 := by
      apply Nat.lt_of_not_ge
      intro big
      have := Nat.mul_le_mul_left (n-k) big
      omega
    omega

end Dice
end

section -- Rectangle

namespace Dice

/-- Both lists use just the slots zero and b. -/
theorem rectangle {n k a b c : Nat} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (h₁ : n*k < a*b) (h₂ : n*k + c*b < n*n) (h₃ : n*k + a*(n-c) < n*n) :
    Feasible n (n*k+1) := by
  let v (m : Nat) := List.replicate m b ++ List.replicate (n-m) 0
  have bx (m : Nat) : Box n (v m) := by simp [v,Box,List.mem_replicate]; grind
  refine ⟨v a,v c,?_,?_,bx a,bx c,?_,?_,?_⟩
  · simp [v]; omega
  · simp [v]; omega
  · simp [v,List.sum_replicate_nat]; omega
  · simp [v,List.sum_replicate_nat]; omega
  · have h : 0 < b := by
      by_cases he : b = 0
      · simp [he] at h₁
      · omega
    simp [v,upper,hi,List.countP_append,List.countP_replicate,
      List.sum_replicate_nat,show ¬ b ≤ 0 by omega]
    have h₄ := Nat.mul_sub a n c
    have h₅ := Nat.sub_mul n a n
    have h₆ := Nat.mul_le_mul_left a hc
    have h₇ := Nat.mul_le_mul_right n ha
    rw [Nat.add_sub_of_le hc]
    omega

/-- A narrow quadratic constraint leaves just one exceptional size above two. -/
theorem narrow_cases {n k S : Nat} (hn : 3 ≤ n)
    (e : n*n = k*k+n*k+S) (hs : k ≤ S+1) (hs' : S ≤ k)
    (lt : 2*n < 3*k+7) : n = 15 := by
  have lo : 3*k < 2*n := by
    by_cases h : 2*n ≤ 3*k
    · have h₁ := Nat.mul_le_mul h h
      have h₂ := Nat.mul_le_mul_left n h
      have h₃ := Nat.mul_le_mul_right n hn
      grind
    · omega
  let t := 2*n-3*k
  have e₁ : 2*n = 3*k+t := by omega
  have e₂ : k*k + 4*S = 4*t*k + t*t := by
    have h₁ := congrArg (fun x => x*x) e₁
    have h₂ := congrArg (fun x => k*x) e₁
    grind
  have h₁ : k < 26 := by
    have h₂ := Nat.mul_le_mul_right k (show t ≤ 6 by omega)
    have h₃ := Nat.mul_le_mul (show t ≤ 6 by omega) (show t ≤ 6 by omega)
    by_cases hk : 26 ≤ k
    · have h₄ := Nat.mul_le_mul_right k hk
      rw [Nat.mul_assoc] at e₂
      omega
    · omega
  have test : ∀ p : Fin 26, ∀ q : Fin 7,
      0 < q.val → (p.val*p.val + 4*p.val = 4*q.val*p.val + q.val*q.val ∨
        p.val*p.val + 4*p.val = 4*q.val*p.val + q.val*q.val + 4) →
        3*p.val + q.val < 6 ∨ 3*p.val + q.val = 30 := by
    decide +kernel
  have result := test ⟨k,h₁⟩ ⟨t,by omega⟩ (by simp; omega) (by simp; omega)
  simp only at result
  omega

theorem beats_floor {n k S : Nat} (hn : 3 ≤ n) (e : n*n = k*k+n*k+S)
    (hs : k ≤ S+1) (h15 : n ≠ 15) (hu : n*n < (k+1)*(k+1)+n*(k+1)) :
    n*k < endpoint n := by
  have kn : k+2 ≤ n := by
    by_cases h : n ≤ k+1
    · have h₁ := Nat.mul_le_mul h h
      have h₂ := Nat.mul_le_mul_right n hn
      have h₃ := Nat.mul_le_mul_right k hn
      grind
    · omega
  have kp : 1 ≤ k := by
    by_cases h : k = 0
    · simp [h] at hu
      have := Nat.mul_le_mul_right n hn
      omega
    · omega
  have f : Feasible n (n*k+1) := by
    by_cases h : k < S
    · apply rectangle (a := k+1) (b := n-1) (c := n-k) (by omega) (by omega) (by omega)
      · have h₁ := congrArg (fun x => (k+1)*x) (show n-1+1=n by omega)
        grind
      · have h₁ := congrArg (fun x => (n-k)*x) (show n-1+1=n by omega)
        have h₂ := congrArg (fun x => n*x) (show n-k+k=n by omega)
        grind
      · rw [show n-(n-k) = k by omega]
        grind
    · have large : 3*k+7 ≤ 2*n := by
        by_cases lt : 2*n < 3*k+7
        · exact False.elim (h15 (narrow_cases hn e hs (by omega) lt))
        · omega
      apply rectangle (a := k+2) (b := n-3) (c := n-k+1) (by omega) (by omega) (by omega)
      · have h₁ := congrArg (fun x => (k+2)*x) (show n-3+3=n by omega)
        grind
      · have h₁ := congrArg (fun x => (n-k+1)*x) (show n-3+3=n by omega)
        have h₂ := congrArg (fun x => n*x) (show n-k+k=n by omega)
        grind
      · have h₁ := congrArg (fun x => (k+2)*x) (show n-(n-k+1)+1=k by omega)
        grind
  by_cases h : n*n < 2*(n*k+1)
  · have s : Spectrum n (n*k+1) := ⟨h,(feasible_iff (by omega) (by omega)).mp f⟩
    exact ((spectrum_iff (by omega)).mp s).2
  · have hp := (endpoint_spec hn).1.1
    omega

end Dice
end

section -- Tiny

namespace Dice

/-- Count the points below the cut and sum a linear bound on either side.
Only the pointwise premise is checked by finite evaluation. -/
theorem fifteen_line {i j H K : Nat} (a b c : Nat)
    (cov : Cover 15 9 i j H K) (h : j ≤ H)
    (line : ∀ x y : Fin 16, i*j + (j-i)*K + (x.val-i)*(y.val-K) + (x.val-j)*y.val < 90 →
      a*x.val + y.val ≤ b + (if y.val ≤ K then c else 0)) :
    ∃ r : Nat, (15-K)*r ≤ 89 ∧ a*136+136 ≤ b*15+c*r := by
  obtain ⟨l,len,sx,sy,pts⟩ := cov
  have agg : ∃ r : Nat, (15-K)*r + (l.map Prod.snd).sum ≤ 15*l.length ∧
      a*(l.map Prod.fst).sum + (l.map Prod.snd).sum ≤ b*l.length+c*r := by
    clear len sx sy
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons p l ih =>
      obtain ⟨⟨px,py,hp⟩,rest⟩ := List.forall_mem_cons.mp pts
      obtain ⟨r,hr,hs⟩ := ih rest
      have base := Nat.mul_le_mul_left i h
      have point := line ⟨p.1,by omega⟩ ⟨p.2,by omega⟩ (by simp only; omega)
      simp only at point
      by_cases low : p.2 ≤ K
      · refine ⟨r+1,?_⟩
        simp only [low, ite_true, List.length_cons, List.map_cons, List.sum_cons,
          Nat.mul_add, Nat.mul_one] at point ⊢
        omega
      · refine ⟨r,?_⟩
        simp only [low, ite_false, List.length_cons, List.map_cons, List.sum_cons,
          Nat.mul_add, Nat.mul_one] at point ⊢
        omega
  obtain ⟨r,hr,hs⟩ := agg
  rw [len] at hr hs
  have hx := Nat.mul_le_mul_left a (show 136 ≤ (l.map Prod.fst).sum by omega)
  exact ⟨r,by omega,by omega⟩

theorem fifteen_cover {i j H K : Nat}
    (opt : (i=0 ∧ j=11 ∧ K=8) ∨ (i=0 ∧ j=14 ∧ K=6) ∨
      (i=1 ∧ j=15 ∧ K=5) ∨ (i=2 ∧ j=15 ∧ K=4))
    (c : Cover 15 9 i j H K) (h : j ≤ H) : False := by
  rcases opt with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · obtain ⟨r,hr,hs⟩ := fifteen_line 2 15 15 c h (by decide +kernel)
    omega
  · obtain ⟨r,hr,hs⟩ := fifteen_line 1 15 5 c h (by decide +kernel)
    omega
  · obtain ⟨r,hr,hs⟩ := fifteen_line 2 17 18 c h (by decide +kernel)
    omega
  · obtain ⟨r,hr,hs⟩ := fifteen_line 1 17 2 c h (by decide +kernel)
    omega

end Dice
end

section -- Small

namespace Dice

def allTo (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | r+1 => f (r+1) && allTo f r

theorem allTo_get {f : Nat → Bool} {r a : Nat} (h : allTo f r = true)
    (ha : a ≤ r) : f a = true := by
  induction r with
  | zero => simpa [allTo, show a=0 by omega] using h
  | succ r ih =>
    rw [allTo, Bool.and_eq_true] at h
    rcases Nat.le_succ_iff.mp ha with l | rfl
    · exact ih h.2 l
    · exact h.1

def cutTest (n k i j H K : Nat) : Bool :=
  if n=15 then decide (k=9 ∧ ((i=0 ∧ j=11 ∧ K=8) ∨ (i=0 ∧ j=14 ∧ K=6) ∨
      (i=1 ∧ j=15 ∧ K=5) ∨ (i=2 ∧ j=15 ∧ K=4)))
  else diagonalTest n k i j H K

def checkCut (n k j H i : Nat) : Bool :=
  let U := min k ((n*(n-k)-1-i*H)/(j-i))
  if i*H < n*(n-k) ∧ (k-i)*(k-U) < (j-k)*(H-k) then
    allTo (fun K => if (k-i)*(k-K) < (j-k)*(H-k) ∧ (j=H → i ≤ K)
      then cutTest n k i j H K else true) U
  else true

def smallCheck (n k : Nat) : Bool :=
  if 3 ≤ n ∧ k*k+n*k ≤ n*n ∧ n*n < (k+1)*(k+1)+n*(k+1) ∧
      (n*n+2 ≤ k*k+n*k+k ∨ n=15) then
    allTo (fun m =>
      let j := n-m
      allTo (fun b =>
        let H := n-b
        if j*(k*k) < k*(n*(n-k)) + j*((j-k)*(H-k)) then
          allTo (checkCut n k j H) k
        else true) m) (n-k-1)
  else true

set_option maxHeartbeats 4000000 in
theorem small_ok : allTo (fun n => allTo (smallCheck n) n) 78 = true := by
  decide +kernel
attribute [local irreducible] allTo smallCheck checkCut cutTest

theorem small_excludes {n k i j H K : Nat} (hn : 3 ≤ n) (limit : n ≤ 78)
    (e : k*k+n*k ≤ n*n) (up : n*n < (k+1)*(k+1)+n*(k+1))
    (s : n*n+2 ≤ k*k+n*k+k ∨ n=15)
    (h1 : i ≤ k) (h2 : k < j) (h3 : j ≤ H) (h4 : K ≤ k) (h5 : H ≤ n)
    (h7 : (k-i)*(k-K) < (j-k)*(H-k)) (cost : i*H+(j-i)*K < n*(n-k))
    (ht : j = H → i ≤ K) (c : Cover n k i j H K) : False := by
  have top : allTo (smallCheck n) n = true := allTo_get (f:=fun v => allTo (smallCheck v) v) small_ok limit
  have a := allTo_get top (show k ≤ n by omega)
  change smallCheck n k = true at a
  rw [smallCheck, ite_eq_left ⟨hn,e,up,s⟩] at a
  have b := allTo_get a (show n-j ≤ n-k-1 by omega)
  dsimp only at b
  rw [show n-(n-j)=j by omega] at b
  have d := allTo_get b (show n-H ≤ n-j by omega)
  rw [show n-(n-H)=H by omega] at d
  have bd : j*(k*k) < k*(n*(n-k)) + j*((j-k)*(H-k)) := by
    have f := chord_area h1 h2 (by omega) h4 h3 (Nat.le_refl H) h7
    rw [Nat.min_eq_left (show j-k ≤ H-k by omega)] at f
    have p := Nat.mul_le_mul_left k (Nat.le_of_lt cost)
    have : k+(j-k)=j := by omega
    dsimp only at f
    rw [← Nat.add_mul, this, Nat.mul_comm (H-k) j, ← Nat.mul_assoc (j-k) j, Nat.mul_comm (j-k) j, Nat.mul_assoc j] at f
    omega
  rw [ite_eq_left bd] at d
  have z := allTo_get d h1
  let U := min k ((n*(n-k)-1-i*H)/(j-i))
  have ku : K ≤ U := by
    apply Nat.le_min.mpr
    refine ⟨h4,(Nat.le_div_iff_mul_le (show 0 < j-i by omega)).mpr ?_⟩
    rw [Nat.mul_comm K];omega
  have cond : i*H < n*(n-k) ∧ (k-i)*(k-U) < (j-k)*(H-k) := by
    have := Nat.mul_le_mul_left (k-i) (show k-U ≤ k-K by omega)
    omega
  unfold U at cond
  rw [checkCut,ite_eq_left cond] at z
  have last := allTo_get z ku
  rw [ite_eq_left ⟨h7,ht⟩,cutTest] at last
  split at last
  · next eq =>
    simp only [decide_eq_true_eq] at last
    obtain ⟨rfl,opt⟩ := last
    subst n
    exact fifteen_cover opt c h3
  · exact diagonal_excludes (by omega) h4 last c

end Dice
end

section -- Pell

namespace Dice

/-- The substitution preserves the positive unit norm and increases the first coordinate. -/
theorem pell_pair (B : Nat) :
    ∃ Q P : Nat, B < Q ∧ 3*Q ≤ 5*P ∧ 50*P ≤ 31*Q ∧ Q*Q = P*P + Q*P + 1 := by
  induction B with
  | zero => exact ⟨5, 3, by decide⟩
  | succ B ih =>
    obtain ⟨Q,P,h,hp,hq,e⟩ := ih
    exact ⟨2*Q+P,Q+P,by omega,by omega,by omega,by grind⟩

theorem pell_large (B : Nat) :
    ∃ Q P : Nat, B < Q ∧ Q ≤ 2*P ∧ 3*P ≤ 2*Q ∧ Q*Q = P*P + Q*P + 1 := by
  obtain ⟨Q,P,h,hp,hq,e⟩ := pell_pair B
  exact ⟨Q,P,h,by omega,by omega,e⟩

/-- A grid point above the plateau that is still below the quadratic bound. -/
theorem gap_witness {n k S : Nat} (hn : 1000 ≤ n) (hk : 50*k ≤ 31*n)
    (he : n*n = k*k + n*k + S) (hl : 59*n ≤ 100*S) :
    ∃ w : Nat, w*w + n*n*w ≤ n*n*(n*n) ∧ n ≤ 4*(w - n*k) := by
  let d := (n+3)/4
  have hd : 50*d ≤ 13*n := by omega
  refine ⟨n*k+d, ?_, by omega⟩
  have inc : 4*(2*n*k+n*n+d) ≤ 9*(n*n) := by
    have h1 : 50*(n*k) ≤ 31*(n*n) := by
      have := Nat.mul_le_mul_left n hk
      grind
    have h2 := Nat.mul_le_mul_right n hn
    rw [Nat.mul_assoc]
    omega
  have cost : (2*n*k+n*n+d)*d ≤ n*n*S := by
    have h₁ := Nat.mul_le_mul inc hd
    have h₂ := Nat.mul_le_mul_left (n*n) hl
    grind
  have := congrArg (fun t => (n*n)*t) he
  grind

/-- Scale each solution by P-1 so that the slack is just below the plateau cutoff. -/
theorem gap_sequence (B : Nat) :
    ∃ n k S w : Nat, B < n ∧ 1000 ≤ n ∧ n*n = k*k + n*k + S ∧ S + 2 ≤ k ∧
      w*w + n*n*w ≤ n*n*(n*n) ∧ n ≤ 4*(w - n*k) := by
  obtain ⟨Q,P,h,hp,hq,e⟩ := pell_pair (B+1000)
  let s := P-1
  have pos : 2 ≤ s := by omega
  have big : Q ≤ Q*s := by simpa using Nat.mul_le_mul_left Q (show 1 ≤ s by omega)
  have eq : Q*s*(Q*s) = P*s*(P*s) + Q*s*(P*s) + s*s := by
    have := congrArg (fun t => t*(s*s)) e
    grind
  have small : s*s + 2 ≤ P*s := by
    have hs : P = s+1 := by omega
    have := congrArg (fun t => t*s) hs
    simp only [Nat.add_mul, Nat.one_mul] at this
    omega
  have slope : 50*(P*s) ≤ 31*(Q*s) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right s (by omega)
  have slack : 59*(Q*s) ≤ 100*(s*s) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right s (by omega)
  obtain ⟨w,hw,hw'⟩ := gap_witness (by omega) slope eq slack
  exact ⟨Q*s,P*s,s*s,w,by omega,by omega,eq,small,hw,hw'⟩

/-- Without scaling, the next grid point already exceeds the quadratic bound. -/
theorem zero_sequence (B : Nat) :
    ∃ n k : Nat, B < n ∧ 1000 ≤ n ∧ n*n = k*k + n*k + 1 ∧
      n*n*(n*n) < (n*k+1)*(n*k+1)+n*n*(n*k+1) := by
  obtain ⟨n,k,h,_,_,e⟩ := pell_large (B+1000)
  refine ⟨n,k,by omega,by omega,e,?_⟩
  have := congrArg (fun t => (n*n)*t) e
  grind

end Dice
end

section -- Endpoint

namespace Dice

/-- Integer formulation of the floor of N times the positive golden root. -/
def Golden (N k : Nat) : Prop :=
  k*k + N*k ≤ N*N ∧ N*N < (k+1)*(k+1) + N*(k+1)

theorem golden_exists (N : Nat) : ∃ k, Golden N k := by
  have search (m : Nat) (h : N*N < (m+1)*(m+1)+N*(m+1)) : ∃ k, Golden N k := by
    induction m with
    | zero => exact ⟨0,by simp,h⟩
    | succ m ih =>
      by_cases b : N*N < (m+1)*(m+1)+N*(m+1)
      · exact ih b
      · exact ⟨m+1,by omega,h⟩
  exact search N (by have := Nat.mul_self_lt_mul_self (show N < N+1 by omega); omega)

theorem Golden.top {N k w : Nat} (h : Golden N k) (e : w*w + N*w ≤ N*N) : w ≤ k := by
  apply Nat.le_of_not_lt
  intro b
  exact Nat.not_le.mpr h.2 (Nat.le_trans
    (Nat.add_le_add (Nat.mul_self_le_mul_self b) (Nat.mul_le_mul_left N b)) e)

theorem endpoint_feasible {n : Nat} (hn : 3 ≤ n) : Feasible n (endpoint n) :=
  let h := (endpoint_spec hn).1
  (feasible_iff (by omega) (Nat.le_of_lt h.1)).mpr h.2

/-- A rectangle of width and height k gives a lower bound even if nk is not strict. -/
theorem square_lower {n k : Nat} (hn : 3 ≤ n) (h : k*k+n*k ≤ n*n) :
    n*k ≤ endpoint n := by
  by_cases majority : n*n < 2*(n*k)
  · have kn : k ≤ n := by
      apply Nat.le_of_not_lt
      intro bad
      have := Nat.mul_self_lt_mul_self bad
      omega
    have pos : 0 < k := by
      by_cases e : k = 0
      · simp [e] at majority
      · omega
    let x := List.replicate n k
    let z := List.replicate k k ++ List.replicate (n-k) 0
    have f : Feasible n (n*k) := by
      refine ⟨x,z,by simp [x],by simp [z];omega,?_,?_,?_,?_,?_⟩
      · simp [Box,x,List.mem_replicate]; grind
      · simp [Box,z,List.mem_replicate]; grind
      · simp [x,List.sum_replicate_nat]
      · simp [z,List.sum_replicate_nat]; omega
      · simp [upper,x,z,hi,List.sum_replicate_nat,List.countP_append,List.countP_replicate,
          Nat.not_le.mpr pos]
    exact ((spectrum_iff (by omega)).mp
      ⟨majority,(feasible_iff (by omega) (by omega)).mp f⟩).2
  · have := (endpoint_spec hn).1.1
    omega

/-- Above the golden slope even the continuous chord relaxation is impossible. -/
theorem no_chord_above {N k i j H K : Nat}
    (h1 : i ≤ k) (h2 : k < j) (h3 : k < H) (h4 : K ≤ k)
    (h5 : j ≤ N) (h6 : H ≤ N) (h7 : (k-i)*(k-K) < (j-k)*(H-k))
    (he : N*(N-k) ≤ k*k) : k*k < i*H + (j-i)*K := by
  let d := min (j-k) (H-k)
  have a := chord_area h1 h2 h3 h4 h5 h6 h7
  have b := Nat.mul_le_mul_left d (Nat.le_trans
    (Nat.mul_le_mul_left (N-k) (show k+d ≤ N by omega))
    (by rwa [Nat.mul_comm (N-k) N]))
  have c : k*(k*k) < k*(i*H + (j-i)*K) := by dsimp [d] at b; omega
  exact Nat.lt_of_mul_lt_mul_left c

/-- The quadratic upper bound in integer form. Scale by n*m and test just
below w/n so both averages are strict, even in the case of equality. -/
theorem feasible_golden {n w : Nat} (hn : 0 < n) (f : Feasible n w) :
    w*w + n*n*w ≤ n*n*(n*n) := by
  apply Nat.le_of_not_lt
  intro bad
  have hw : w ≤ n*n := by obtain ⟨_,_,_,_,_,_,_,e,_⟩ := f; omega
  have pw : 0 < w := by
    by_cases e : w = 0
    · simp [e] at bad
    · omega
  let m := 3*(n*n)+1
  let t := n*m
  let k := m*w-1
  let N := t*n
  have pm : 0 < m := by omega
  have tk : k+1 = m*w := by have := Nat.mul_pos pm pw; omega
  have nt : N = m*(n*n) := by unfold N t; grind
  have kn : k < N := by have := Nat.mul_le_mul_left m hw; omega
  have big : N*N ≤ k*k + N*k := by
    have e := Nat.mul_le_mul_left (m*m) bad
    have id : N*N + m*m ≤ (k+1)*(k+1) + N*(k+1) := by
      rw [nt,tk]
      change m*m * (n*n*(n*n)+1) ≤ _ at e
      grind
    have cost : 2*k+1+N ≤ m*m := by
      have lim : m*m = 3*N+m := by
        conv => lhs; rhs; unfold m
        grind
      omega
    grind
  have hb : N*(N-k) ≤ k*k := by rw [Nat.mul_sub]; omega
  have cut : n*k < t*w := by
    have := Nat.mul_lt_mul_of_pos_left (show k < m*w by omega) hn
    rwa [← Nat.mul_assoc] at this
  have cost : N*N ≤ k*k + t*t*w := by
    have c := Nat.mul_le_mul_left t (Nat.le_of_lt cut)
    have eq : N*k = t*(n*k) := by unfold N; grind
    rw [Nat.mul_assoc t t w]; omega
  unfold N at cost
  rcases feasible_chord f cut with ⟨j,H,hj,hh,_,_,e⟩|⟨i,j,H,K,a,b,c,d,g,h,l,e⟩
  · have := Nat.mul_lt_mul_of_lt_of_lt hj hh
    omega
  · have := no_chord_above a b c d g h l hb
    omega

theorem endpoint_band {n k R : Nat} (hn : 3 ≤ n) (hk : Golden n k)
    (hr : Golden (n*n) R) :
    n*k ≤ endpoint n ∧ endpoint n ≤ R ∧ R < n*k+n := by
  refine ⟨square_lower hn hk.1,hr.top (feasible_golden (by omega) (endpoint_feasible hn)),?_⟩
  have up : n*n*(n*n) < (n*k+n)*(n*k+n) + n*n*(n*k+n) := by
    have := Nat.mul_lt_mul_of_pos_left hk.2 (Nat.mul_pos (show 0 < n by omega) (show 0 < n by omega))
    grind
  apply Nat.lt_of_not_ge
  intro bad
  exact Nat.not_le.mpr up (Nat.le_trans
    (Nat.add_le_add (Nat.mul_self_le_mul_self bad) (Nat.mul_le_mul_left _ bad)) hr.1)


theorem sorted_excluded {n k S i j H K : Nat} (hn : 3 ≤ n)
    (hk : Golden n k) (e : n*n=k*k+n*k+S) (s : S+2 ≤ k ∨ n=15)
    (h1 : i ≤ k) (h2 : k < j) (h3 : j ≤ H) (h4 : K ≤ k) (h5 : H ≤ n)
    (h7 : (k-i)*(k-K) < (j-k)*(H-k)) (cost : i*H+(j-i)*K < n*(n-k))
    (ht : j = H → i ≤ K) (c : Cover n k i j H K) : False := by
  by_cases low : n ≤ 78
  · exact small_excludes hn low hk.1 hk.2 (by omega) h1 h2 h3 h4 h5 h7 cost ht c
  have sm : S+2 ≤ k := by omega
  have hu : 8*k < 13*(n-k) := by
    apply Nat.lt_of_not_ge
    intro h
    have r : 13*n ≤ 21*k := by omega
    have t := Nat.mul_self_le_mul_self r
    have u := Nat.mul_le_mul_left n r
    have v := Nat.mul_pos (show 0 < n by omega) (show 0 < n by omega)
    grind
  have hl : 30 ≤ n-k := by omega
  have hg : 3*(n-k) < 2*k := by
    apply Nat.lt_of_not_ge
    intro h
    have r : 5*k ≤ 3*n := by omega
    have t := Nat.mul_self_le_mul_self r
    have u := Nat.mul_le_mul_left n r
    have v := Nat.mul_le_mul_left n (show 79 ≤ n by omega)
    grind
  have he : n*(n-k) = k*k+S := by rw [Nat.mul_sub];omega
  obtain ⟨rfl,opts⟩ := shape_sorted hl hg hu he sm h1 h2 h3 h4 h5 h7 cost ht
  exact split_impossible hl hg he sm (by omega) h3 opts cost c

/-- Exact test for the lower endpoint of the golden band. -/
theorem plateau_iff {n k S : Nat} (hn : 3 ≤ n) (hk : Golden n k)
    (e : n*n=k*k+n*k+S) :
    endpoint n = n*k ↔ S+2 ≤ k ∨ n = 15 := by
  constructor
  · intro h
    by_cases a : S+2 ≤ k
    · exact .inl a
    · by_cases b : n=15
      · exact .inr b
      · have := beats_floor hn e (by omega) b hk.2
        omega
  intro s
  apply Nat.le_antisymm _ (square_lower hn hk.1)
  apply Nat.le_of_not_lt
  intro high
  rcases feasible_cover (endpoint_feasible hn) high with
    ⟨j,H,hj,hH,_,_,h⟩|⟨i,j,H,K,h1,h2,h3,h4,h5,h6,h7,cost,c,ct⟩
  · have t := Nat.mul_le_mul (show k+1 ≤ j by omega) (show k+1 ≤ H by omega)
    rw [Nat.mul_sub] at h
    have small : S ≤ k := by
      rcases s with y|rfl
      · omega
      · have h9 : Golden 15 9 := by unfold Golden; decide +kernel
        have := h9.top hk.1
        have := hk.top h9.1
        have eq : k = 9 := by omega
        subst k
        omega
    rw [Nat.succ_mul,Nat.mul_succ] at t
    omega
  · by_cases b : j < H ∨ j=H ∧ i ≤ K
    · exact sorted_excluded hn hk e s h1 h2 (by omega) h4 h6 h7 cost (by omega) c
    · have symm : i*H + (j-i)*K = K*j + (H-K)*i := by
        have : j-i+i=j := by omega
        have : H-K+K=H := by omega
        grind
      rw [symm] at cost
      exact sorted_excluded hn hk e s h4 h3 (by omega) h1 h5
        (by rwa [Nat.mul_comm,Nat.mul_comm (H-k)]) cost (by omega) ct

theorem endpoint_fifteen : endpoint 15 = 135 :=
  (plateau_iff (n:=15) (k:=9) (S:=9) (by decide) (by unfold Golden; decide +kernel) rfl).mpr (.inr rfl)

theorem linear_gap (B : Nat) :
    ∃ n R, B < n ∧ 3 ≤ n ∧ Golden (n*n) R ∧ n ≤ 4*(R-endpoint n) := by
  obtain ⟨n,k,S,w,b,hn,e,h,hw,d⟩ := gap_sequence B
  have hk : Golden n k := by
    constructor
    · omega
    · rw [Nat.succ_mul,Nat.mul_succ,Nat.mul_succ]
      omega
  obtain ⟨R,hr⟩ := golden_exists (n*n)
  have eq := (plateau_iff (by omega) hk e).mpr (.inl h)
  have := hr.top hw
  exact ⟨n,R,b,by omega,hr,by omega⟩

theorem zero_gap (B : Nat) :
    ∃ n R, B < n ∧ 3 ≤ n ∧ Golden (n*n) R ∧ R = endpoint n := by
  obtain ⟨n,k,b,hn,e,h⟩ := zero_sequence B
  have he : Golden (n*n) (n*k) := by
    refine ⟨?_,h⟩
    have := congrArg (fun x => (n*n)*x) e
    grind
  have lo := square_lower (by omega) (show k*k+n*k ≤ n*n by omega)
  have up := he.top (feasible_golden (by omega) (endpoint_feasible (show 3 ≤ n by omega)))
  exact ⟨n,n*k,b,by omega,he,by omega⟩

end Dice
end

section -- Family
namespace Dice

def f (x : Vec) (j : Nat) := x.countP fun i => decide (i ≤ j)

theorem upper_cons (x z : Vec) (j : Nat) :
    upper x (j::z) = f x j + upper x z := by
  induction x with
  | nil => rfl
  | cons i x ih =>
    simp only [upper,f,hi,List.map_cons,List.sum_cons,List.countP_cons] at ih ⊢
    omega

theorem slopes {x : Vec} (lx : x.length = 4) (bx : Box 6 x) (sx : 15 ≤ x.sum) :
    (∀ j, f x j ≤ j) ∨ (∀ j, 5*f x j ≤ 5+3*j) := by
  have len : ∃ a b c d, x = [a,b,c,d] := by
    cases x with
    | nil => simp at lx
    | cons a t =>
      cases t with
      | nil => simp at lx
      | cons b u =>
        cases u with
        | nil => simp at lx
        | cons c v =>
          obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj lx)))
          exact ⟨a,b,c,d,rfl⟩
  obtain ⟨a,b,c,d,rfl⟩ := len
  simp [Box] at bx
  simp at sx
  by_cases zero : a=0 ∨ b=0 ∨ c=0 ∨ d=0
  · right
    intro j
    simp [f,List.countP_cons]
    repeat first | omega | split
  · left
    intro j
    simp [f,List.countP_cons]
    repeat first | omega | split

theorem family_bound {x z : Vec} (lx : x.length = 4) (bx : Box 6 x)
    (sx : 15 ≤ x.sum) (hz : 0 < z.length) (sz : 4*z.sum ≤ 9*z.length) :
    2*upper x z < 5*z.length := by
  rcases slopes lx bx sx with h|h
  · have line (v : Vec) : upper x v ≤ v.sum := by
      induction v with
      | nil => have := complement [] x; simp [lower] at this; simp [this]
      | cons j t ih =>
        rw [upper_cons,List.sum_cons]
        exact Nat.add_le_add (h j) ih
    have := line z
    omega
  · have line (v : Vec) : 5*upper x v ≤ 5*v.length + 3*v.sum := by
      induction v with
      | nil => have := complement [] x; simp [lower] at this; simp [this]
      | cons j t ih =>
        rw [upper_cons,List.sum_cons,List.length_cons]
        have := h j
        omega
    have := line z
    omega

theorem family_witness {m : Nat} (hm : 0 < m) :
    Scores 4 6 (6*m) 14 (21*m) (14*m) := by
  apply (dominated (by decide) (by omega) (by omega) (by omega)).mpr
  let x := [0,4,5,5]
  let z := List.replicate (3*m) 0 ++ List.replicate (3*m) 5
  have bz : Box 6 z := by simp [Box,z,List.mem_replicate]; grind
  refine ⟨x,z,rfl,?_,by simp [Box,x],bz,by decide,?_,?_⟩
  · simp [z]; omega
  · simp [z,List.sum_replicate_nat]; omega
  · simp [x,z,upper,hi,List.countP_append,List.countP_replicate]; omega

/-- Exact spectrum for face counts 4, 6 and any positive c, indexed by
the first score. The common probability is p/24. -/
theorem family_iff {c p : Nat} (hc : 0 < c) :
    (∃ q r, Scores 4 6 c p q r ∧ Lattice.Strict 4 6 c p q r) ↔
    (p = 13 ∧ 12 ∣ c) ∨ (p = 14 ∧ 6 ∣ c) := by
  constructor
  · rintro ⟨q,r,⟨w,ha,hb,hc',wp,wq,wr⟩,h,e,d⟩
    obtain ⟨x,z,lx,lz,bx,_,sx,sz,_,u⟩ := extract_slots w
    rw [ha] at lx
    rw [hc'] at lz
    rw [hb] at bx
    rw [wp] at sx
    rw [wq,hb,hc'] at sz
    rw [wr] at u
    have bound : p < 15 := by
      by_cases big : 15 ≤ p
      · have eq := Nat.mul_le_mul_right (6*c) big
        have dr := Nat.mul_le_mul_right (4*c) big
        have := family_bound (z := z) lx bx (by omega) (by omega) (by omega)
        omega
      · omega
    rcases (show p=13 ∨ p=14 by omega) with rfl|rfl
    · left; exact ⟨rfl,by omega⟩
    · right; exact ⟨rfl,by omega⟩
  · rintro (⟨rfl,m,rfl⟩|⟨rfl,m,rfl⟩)
    · have s := family_witness (m := 2*m) (by omega)
      rw [show 6*(2*m)=12*m by omega] at s
      refine ⟨39*m,26*m,?_,by omega,by omega,by omega⟩
      exact down_closed (by decide) hc (by omega) (by omega) (by decide)
        (by omega) (by omega) s
    · exact ⟨21*m,14*m,family_witness (by omega),by omega,by omega,by omega⟩

end Dice
end

section -- Examples
namespace Dice

theorem bracket {n w : Nat} (pos : 3 ≤ n) (half : n*n < 2*w)
    (ok : testScore n w = true) (no : testScore n (w+1) = false) :
    endpoint n = w := by
  have hn : 0 < n := by omega
  have lower := ((spectrum_iff hn).mp ⟨half,(test_iff hn (by omega)).mp ok⟩).2
  by_cases bigger : w + 1 ≤ endpoint n
  · have att := ((spectrum_iff (w := w+1) hn).mpr ⟨by omega,bigger⟩).2
    have yes := (test_iff hn (by omega)).mpr att
    simp [no] at yes
  · omega

theorem example_three : endpoint 3 = 5 := by
  apply bracket <;> decide +kernel
theorem example_four : endpoint 4 = 9 := by
  apply bracket <;> decide +kernel
theorem example_five : endpoint 5 = 15 := by
  apply bracket <;> decide +kernel
theorem example_six : endpoint 6 = 21 := by
  apply bracket <;> decide +kernel
theorem example_seven : endpoint 7 = 29 := by
  apply bracket <;> decide +kernel
theorem example_eight : endpoint 8 = 39 := by
  apply bracket <;> decide +kernel

end Dice

/-- In particular, 22/36 passes the quadratic golden-ratio test. -/
theorem Dice.six_rounding : 22*22 + 22*36 < 36*36 ∧ 36*36 < 23*23 + 23*36 := by
  decide
end

section -- Labels
namespace Dice
open Face

/-- Assign each of the consecutive labels to one of the three dice. -/
def encode {n : Nat} (owner : Fin n → Face) : Word := List.ofFn owner

theorem encoding {n : Nat} (w : Word) (h : w.length = n) :
    ∃ f : Fin n → Face, encode f = w ∧ ∀ g : Fin n → Face, encode g = w → g = f := by
  subst n
  refine ⟨fun i => w[i.val], List.ofFn_getElem, ?_⟩
  intro g eq
  funext i
  unfold encode at eq
  have hi : i.val < (List.ofFn g).length := by simp
  have e := List.getElem_ofFn hi
  exact e.symm.trans (by simp [eq])

theorem word_length (w : Word) : w.length = w.count A + w.count B + w.count C := by
  induction w with
  | nil => rfl
  | cons d w ih => cases d <;> simp <;> omega

def labels (d : Face) (start : Nat) : Word → List Nat
  | [] => []
  | h :: t =>
    let rest := labels d (start+1) t
    if h = d then start :: rest else rest

theorem labels_length (d : Face) (s : Nat) (w : Word) :
    (labels d s w).length = w.count d := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    by_cases h : a = d <;> simp [labels,h,ih]

theorem labels_ge (d : Face) (s : Nat) (w : Word) : ∀ a ∈ labels d s w, s ≤ a := by
  induction w generalizing s with
  | nil => simp [labels]
  | cons b w ih =>
    intro a h
    simp only [labels] at h
    split at h
    · rcases List.mem_cons.mp h with rfl|ha
      · exact .refl
      · exact Nat.le_trans (Nat.le_succ _) (ih _ _ ha)
    · exact Nat.le_trans (Nat.le_succ _) (ih _ _ h)

def pairs (xs ys : List Nat) : Nat :=
  (ys.map fun y => xs.countP (fun x => decide (y < x))).sum

theorem add_min (s : Nat) (xs ys : List Nat) (h : ∀ a ∈ ys, s ≤ a) :
    pairs (s::xs) ys = pairs xs ys := by
  unfold pairs
  congr 1
  apply List.map_congr_left
  intro a ha
  simp [Nat.not_lt.mpr (h a ha)]

theorem below_all (s : Nat) (xs : List Nat) (h : ∀ a ∈ xs, s+1 ≤ a) :
    xs.countP (fun x => decide (s < x)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.countP_cons,ih (fun b hb => h b (by simp [hb]))]
    have : s < a := h a (by simp)
    simp [this]

theorem wins_pairs (x y : Face) (w : Word) (s : Nat) :
    wins x y w = pairs (labels x s w) (labels y s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    have m := add_min s (labels x (s+1) w) (labels y (s+1) w)
      (fun b hb => Nat.le_trans (Nat.le_succ _) (labels_ge y _ _ _ hb))
    have b := below_all s _ (labels_ge x (s+1) w)
    have p : pairs (labels x (s+1) w) (s :: labels y (s+1) w) =
        w.count x + wins x y w := by
      rw [ih (s+1)]
      simp only [pairs,List.map_cons,List.sum_cons,b,labels_length]
    rw [wins,labels,labels]
    have m' := add_min s (labels x (s+1) w) (s :: labels y (s+1) w) (by
      intro b hb
      rcases List.mem_cons.mp hb with rfl|h
      · exact .refl
      · exact Nat.le_trans (Nat.le_succ _) (labels_ge _ _ _ _ h))
    by_cases hx : a = x
    · rw [ite_eq_left hx]
      split
      · exact p.symm.trans m'.symm
      · rw [Nat.zero_add]; exact (ih _).trans m.symm
    · rw [ite_eq_right hx]
      split
      · exact p.symm
      · rw [Nat.zero_add]; exact ih _

end Dice
end

section -- Sharp

namespace Dice

theorem lo_binary {z : Vec} (bz : Box 1 z) : lo z 0 = z.sum := by
  induction z with
  | nil => rfl
  | cons b z ih =>
    rw [Transfer.boxCons] at bz
    specialize ih bz.2
    unfold lo at *
    rw [List.countP_cons,List.sum_cons,ih]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem lo_binary_one {z : Vec} (bz : Box 1 z) : lo z 1 = 0 := by
  induction z with
  | nil => rfl
  | cons b z ih =>
    rw [Transfer.boxCons] at bz
    specialize ih bz.2
    unfold lo at *
    rw [List.countP_cons,ih]
    simp [Nat.not_lt.mpr bz.1]

theorem binary_lower {x z : Vec} (bx : Box 1 x) (bz : Box 1 z) :
    lower x z = (x.length - x.sum) * z.sum := by
  induction x with
  | nil => simp [lower]
  | cons a x ih =>
    rw [Transfer.boxCons] at bx
    have b := sum_bound bx.2
    rw [Nat.mul_one] at b
    rw [show lower (a :: x) z = lo z a + lower x z from rfl, ih bx.2,
      List.length_cons,List.sum_cons]
    rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl
    · rw [lo_binary bz,Nat.zero_add,Nat.succ_sub b,Nat.succ_mul,Nat.add_comm]
    · rw [lo_binary_one bz,Nat.zero_add,Nat.add_comm 1,Nat.succ_sub_succ_eq_sub]

theorem singleton_middle {a c p q r : Nat} (hp : p ≤ a) (hq : q ≤ c) :
    Scores a 1 c p q r ↔ (a-p)*(c-q) ≤ r ∧ r + p*q ≤ a*c := by
  constructor
  · rintro ⟨w,ha,hk,hc,wp,wq,wr⟩
    obtain ⟨x,z,lx,lz,bx,bz,sx,sz,l,u⟩ := extract_slots w
    rw [hk] at bx bz
    rw [wq,hk,hc,Nat.one_mul] at sz
    have e := complement z x
    rw [binary_lower bx bz,lx,ha,sx,wp,show z.sum = c-q by omega,wr] at l
    rw [binary_lower bz bx,lx,ha,lz,hc,sx,wp,show c-z.sum = q by omega,
      Nat.mul_comm q p,Nat.mul_comm c a] at e
    exact ⟨l,by omega⟩
  · rintro ⟨l,u⟩
    let x := List.replicate (a-p) 0 ++ List.replicate p 1
    let z := List.replicate q 0 ++ List.replicate (c-q) 1
    have lx : x.length = a := by simp [x,Nat.sub_add_cancel hp]
    have lz : z.length = c := by simp [z,Nat.add_sub_of_le hq]
    have sx : x.sum = p := by simp [x,List.sum_replicate_nat]
    have sz : z.sum = c-q := by simp [z,List.sum_replicate_nat]
    have bx : Box 1 x := by simp [Box,x,List.mem_replicate]; grind
    have bz : Box 1 z := by simp [Box,z,List.mem_replicate]; grind
    have e := complement z x
    rw [binary_lower bz bx,lz,lx,sz,sx,Nat.sub_sub_self hq,Nat.mul_comm q p,
      Nat.mul_comm c a] at e
    obtain ⟨w,ha,hk,hc,wp,wq,wr⟩ := Construct.interval bx bz
      (t := r) (by rw [binary_lower bx bz,lx,sx,sz]; exact l) (by omega)
    rw [lz,Nat.one_mul,sz] at wq
    exact ⟨w,ha.trans lx,hk,hc.trans lz,wp.trans sx,by omega,wr⟩

theorem sharp_family (m : Nat) :
    Scores (2*m) 1 (2*m) m m (m*m) ∧
    ∀ r < m*m, ¬ Scores (2*m) 1 (2*m) m m r := by
  have e (r : Nat) := singleton_middle (a := 2*m) (c := 2*m) (p := m) (q := m)
    (r := r) (by omega) (by omega)
  simp only [e,show 2*m-m=m by omega]
  have : 2*m*(2*m) = 4*(m*m) := by grind
  exact ⟨⟨.refl, by omega⟩, fun r h l => by omega⟩

end Dice
end

section -- Dice

namespace Dice

/-- The two prescribed scores are independent before a constraint is put on the third. -/
theorem two_scores {a k c p q : Nat} (hp : p ≤ a*k) (hq : q ≤ k*c) :
    ∃ r, Scores a k c p q r := by
  have vec {a s : Nat} (h : s ≤ a*k) :
      ∃ v : Vec, v.length = a ∧ Box k v ∧ v.sum = s := by
    have b : Box k (List.replicate a k) := by simp [Box,List.mem_replicate]
    obtain ⟨v,l,b',e,_⟩ := Transfer.lower_sum b (s := s) (by simpa [List.sum_replicate_nat])
    exact ⟨v, by simpa using l,b',e⟩
  obtain ⟨x,lx,bx,sx⟩ := vec hp
  obtain ⟨z,lz,bz,sz⟩ := vec (a := c) (s := k*c-q) (by rw [Nat.mul_comm c k];omega)
  obtain ⟨w,ha,hk,hc,sp,sq,sr⟩ := Construct.interval bx bz (.refl) (Transfer.lower_upper x z)
  rw [lz] at sq
  exact ⟨_,w,ha.trans lx,hk,hc.trans lz,sp.trans sx,by omega,sr⟩

/-- In the dominance region only an upper endpoint query is needed. -/
theorem best_one_sided {a k c p q r : Nat} (ha : 0 < a) (hc : 0 < c)
    (avg : a*(k*c-q) ≤ c*p) (quarter : a*c ≤ 4*r) :
    Scores a k c p q r ↔ r < best a k c p q := by
  rw [best_spec]
  constructor
  · exact fun h => ⟨r,h,.refl⟩
  · rintro ⟨R,h,l⟩
    exact down_closed ha hc avg quarter .refl .refl l h

theorem prefix_threshold {n w : Nat} (hn : 0 < n) (hw : n*n < 2*w) :
    w ≤ endpoint n ↔ w < best n n n w w := by
  rw [← best_one_sided hn hn (Nat.mul_le_mul_left n (by omega)) (by omega), ← equal_scores]
  exact ⟨fun h => ((spectrum_iff hn).mpr ⟨hw,h⟩).2,
    fun h => ((spectrum_iff hn).mp ⟨hw,h⟩).2⟩

/-- Rectangular allocation of the three length and two score coordinates. -/
theorem table_bound {n : Nat} (h : 1 ≤ n) :
    (n+1)^3 * (n*n+1)^2 ≤ 32*n^7 := by
  have h₂ := Nat.mul_le_mul_left n h
  rw [Nat.mul_one] at h₂
  have h₃ := Nat.pow_le_pow_left (show n+1 ≤ 2*n by omega) 3
  have h₄ := Nat.pow_le_pow_left (show n*n+1 ≤ 2*(n*n) by omega) 2
  apply Nat.le_trans (Nat.mul_le_mul h₃ h₄)
  exact Nat.le_of_eq (by simp only [Nat.pow_succ,Nat.pow_zero]; grind)


/-- Both recurrences give identical answers to every valid threshold query. -/
theorem recurrences_agree {a b c p q r : Nat} (hq : q ≤ b*c) :
    r < best a b c p q ↔ slotsDP b a c p (b*c-q) r = true := by
  rw [best_spec, slotsDP_iff]
  constructor
  · rintro ⟨R,hw,le⟩
    obtain ⟨x,z,lx,lz,bx,bz,sx,sz,hi⟩ :=
      (slotsDP_iff.mp (scores_iff.mp hw).2.2.1)
    exact ⟨x,z,lx,lz,bx,bz,sx,sz,Nat.le_trans le hi⟩
  · rintro ⟨x,z,lx,lz,bx,bz,sx,sz,le⟩
    obtain ⟨w,wa,wb,wc,wp,wq,wr⟩ := Construct.interval bx bz
      (Transfer.lower_upper x z) (.refl)
    rw [lz] at wq
    exact ⟨_,⟨w,wa.trans lx,wb,wc.trans lz,wp.trans sx,by omega,wr⟩,le⟩

/-- Every rational constant num/den below 1/4 fails for some dominated target. -/
theorem sharp_constant {num den : Nat} (h : 4*num < den) :
    ∃ m r : Nat, 0 < m ∧ num*((2*m)*(2*m)) ≤ den*r ∧ r ≤ m*m ∧
      Scores (2*m) 1 (2*m) m m (m*m) ∧ ¬ Scores (2*m) 1 (2*m) m m r := by
  have pos : 0 < den := by omega
  have b := Nat.mul_le_mul_left den pos
  rw [Nat.mul_one] at b
  have bound := Nat.mul_le_mul_right (den*den) (show 4*num+1 ≤ den by omega)
  rw [Nat.add_mul, Nat.one_mul] at bound
  refine ⟨den,den*den-1,pos,?_,Nat.sub_le _ _,(sharp_family den).1,
    (sharp_family den).2 _ (by omega)⟩
  rw [Nat.mul_sub,Nat.mul_one, show num*(2*den*(2*den))=4*num*(den*den) by grind]
  omega

/-- The divisibility formulation used in the introduction. -/
theorem endpoint_dvd {n k S : Nat} (hn : 3 ≤ n) (hk : Golden n k)
    (e : n*n=k*k+n*k+S) :
    n ∣ endpoint n ↔ S+2 ≤ k ∨ n=15 := by
  rw [← plateau_iff hn hk e]
  constructor
  · obtain ⟨R,hr⟩ := golden_exists (n*n)
    obtain ⟨lo,hi,b⟩ := endpoint_band hn hk hr
    rintro ⟨a,h⟩
    rw [h] at lo hi ⊢
    have h1 := Nat.le_of_mul_le_mul_left lo (by omega)
    have h2 : a < k+1 := Nat.lt_of_mul_lt_mul_left (show n*a < n*(k+1) by rw [Nat.mul_succ];omega)
    rw [show a=k by omega]
  · intro h
    exact ⟨k,h⟩

theorem fifteen_cap : Golden (15*15) 139 := by unfold Golden; decide +kernel

/-- Explicit census accompanying the finite exclusion proof. The order of
the fields is n, i, j, H, K. The preliminary width test is chord_area with
upper coordinate bound H, as in small_excludes. -/
abbrev Cuts := List (Nat × Nat × Nat × Nat × Nat)

def gather (f : Nat → Cuts) : Nat → Cuts
  | 0 => f 0
  | a+1 => gather f a ++ f (a+1)

def smallPairs : Cuts :=
  gather (fun n => gather (fun k =>
    if 3 ≤ n ∧ k*k+n*k ≤ n*n ∧ n*n < (k+1)*(k+1)+n*(k+1) ∧
        (n*n+2 ≤ k*k+n*k+k ∨ n=15) then
      gather (fun d =>
        let j := k+1+d
        gather (fun a =>
          let H := j+a
          if j*(k*k) < k*(n*(n-k)) + j*((j-k)*(H-k)) then
            gather (fun i =>
              let U := min k ((n*(n-k)-1-i*H)/(j-i))
              if i*H < n*(n-k) ∧ (k-i)*(k-U) < (j-k)*(H-k) then
                gather (fun K =>
                  if (k-i)*(k-K) < (j-k)*(H-k) ∧ (j=H → i ≤ K)
                  then [(n,i,j,H,K)] else []) U
              else []) k
          else []) (n-j)) (n-k-1)
    else []) n) 78

set_option maxHeartbeats 4000000 in
theorem small_census : smallPairs =
    [(10,1,10,10,3),(15,0,11,14,8),(15,0,11,15,8),(15,0,14,15,6),
     (15,1,15,15,5),(15,2,15,15,4),(23,0,22,23,9),(23,1,23,23,8),(23,4,23,23,6),
     (36,0,35,36,14),(36,2,35,36,13),(36,1,36,36,13),(44,0,43,44,17),
     (44,1,44,44,16),(44,3,44,44,15),(57,0,56,57,22),(57,1,57,57,21),
     (57,3,57,57,20),(65,1,65,65,24),(70,0,67,70,28),(70,1,68,70,27),
     (70,0,69,70,27),(70,2,69,70,26),(70,1,70,70,26),(70,3,70,70,25),
     (78,0,77,78,30),(78,1,78,78,29)] := by
  decide +kernel

end Dice
end

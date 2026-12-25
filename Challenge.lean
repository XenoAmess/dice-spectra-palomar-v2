module

public import Std

@[expose] public section
/- Each section follows the indicated v1 module. See README.md for the article map. -/
section -- Model
namespace Dice
inductive Face where
  | A | B | C
  deriving DecidableEq, Repr
open Face
abbrev Word := List Face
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
theorem boxCons {a n : Nat} {x : Vec} : Box n (a :: x) ↔ a ≤ n ∧ Box n x := by sorry
theorem gap_balance {x y : Vec} (l : x.length = y.length) : x.sum + gap x y = y.sum + gap y x := by sorry
theorem hi_down {a b : Nat} (h : a ≤ b) (z : Vec) : hi z b ≤ hi z a := by sorry
theorem lo_down {a b : Nat} (h : a ≤ b) (z : Vec) : lo z b ≤ lo z a := by sorry
theorem lo_hi (a : Nat) (z : Vec) : lo z a ≤ hi z a := by sorry
theorem lower_upper (x z : Vec) : lower x z ≤ upper x z := by sorry
theorem raise_one {n : Nat} {x y : Vec} (l : x.length = y.length) (bx : Box n x) (by' : Box n y) (h : 0 < gap x y) : ∃ r : Vec, r.length = x.length ∧ Box n r ∧ r.sum = x.sum + 1 ∧ gap r y + 1 = gap x y ∧ (∀ z, lower x z ≤ upper r z) ∧ (∀ a, hi x a ≤ hi r a) := by sorry
theorem drop_one {n : Nat} {x y : Vec} (l : x.length = y.length) (bx : Box n x) (h : 0 < gap y x) : ∃ r : Vec, r.length = x.length ∧ Box n r ∧ r.sum + 1 = x.sum ∧ gap r y = gap x y ∧ (∀ z, upper x z ≤ upper r z) := by sorry
theorem gap_zero {x y : Vec} (len : x.length = y.length) (g : gap x y = 0) (z : Vec) : lower x z ≤ lower y z := by sorry
theorem cross {n t : Nat} {x y z : Vec} (len : x.length = y.length) (bx : Box n x) (by' : Box n y) (s : y.sum ≤ x.sum) (u : t ≤ upper x z) (l : lower y z ≤ t) : ∃ r : Vec, r.length = x.length ∧ Box n r ∧ r.sum = x.sum ∧ lower r z ≤ t ∧ t ≤ upper r z := by sorry
theorem lower_sum {n s : Nat} {x : Vec} (bx : Box n x) (le : s ≤ x.sum) : ∃ r : Vec, r.length = x.length ∧ Box n r ∧ r.sum = s ∧ ∀ z, upper x z ≤ upper r z := by sorry
theorem mono_second {p z : Vec} (h : ∀ a, hi z a ≤ hi p a) (x : Vec) : upper x z ≤ upper x p := by sorry
theorem raise_sum {n t : Nat} {z : Vec} (bz : Box n z) (le : z.sum ≤ t) (bd : t ≤ z.length*n) : ∃ r : Vec, r.length = z.length ∧ Box n r ∧ r.sum = t ∧ ∀ x, upper x z ≤ upper x r := by sorry
end Transfer
end Dice
end
section -- Extract
namespace Dice
open Face
theorem box_lift {m : Nat} {x : Vec} (h : Box m x) : Box (m+1) (x.map Nat.succ) := by sorry
theorem sum_lift (x : Vec) : (x.map Nat.succ).sum = x.sum + x.length := by sorry
theorem lower_lift (x z : Vec) : lower (x.map Nat.succ) (z.map Nat.succ) = lower x z := by sorry
theorem upper_lift (x z : Vec) : upper (x.map Nat.succ) (z.map Nat.succ) = upper x z := by sorry
theorem lower_zero (x z : Vec) : lower x (0 :: z) = lower x z := by sorry
theorem upper_zero (x z : Vec) : upper x z ≤ upper x (0 :: z) := by sorry
theorem extract_slots (s : Word) : ∃ x z : Vec, x.length = s.count A ∧ z.length = s.count C ∧ Box (s.count B) x ∧ Box (s.count B) z ∧ x.sum = wins A B s ∧ wins B C s + z.sum = s.count B * s.count C ∧ lower x z ≤ wins C A s ∧ wins C A s ≤ upper x z := by sorry
theorem spectrum_three : Spectrum 3 5 := by sorry
theorem spectrum_four : Spectrum 4 9 := by sorry
theorem spectrum_six : Spectrum 6 21 := by sorry
theorem length_two {x : Vec} (h : x.length = 2) : ∃ a b : Nat, x = [a,b] := by sorry
theorem spectrum_small_empty {n w : Nat} (h : n ≤ 2) : ¬ Spectrum n w := by sorry
theorem wins_cat (x y : Face) (s t : Word) : wins x y (s ++ t) = wins x y s + s.count y * t.count x + wins x y t := by sorry
theorem spectrum_add_two {n w : Nat} (h : Spectrum n w) : Spectrum (n + 2) (w + 2*n + 2) := by sorry
theorem spectrum_nonempty {n : Nat} (h : 3 ≤ n) : ∃ w, Spectrum n w := by sorry
theorem row_complement (a : Nat) (x z : Vec) : lo z a + upper z (a :: x) = z.length + upper z x := by sorry
theorem complement (x z : Vec) : lower x z + upper z x = x.length * z.length := by sorry
theorem diagonal_bound (x : Vec) : 2 * lower x x ≤ x.length * x.length := by sorry
end Dice
end
section -- Construct
namespace Dice
open Face
namespace Construct
def positions (d : Face) : Word → Vec
  | [] => []
  | f :: s =>
    if f = B then (positions d s).map Nat.succ
    else if f = d then 0 :: positions d s
    else positions d s
theorem positions_length (s : Word) {d : Face} (h : d ≠ B) : (positions d s).length = s.count d := by sorry
theorem perm_sum {x y : Vec} (p : x.Perm y) : x.sum = y.sum := by sorry
theorem sum_succ (v : Vec) : (v.map Nat.succ).sum = v.sum + v.length := by sorry
theorem positions_scores (s : Word) {d : Face} (h : d ≠ B) : wins d B s = (positions d s).sum ∧ wins B d s + (positions d s).sum = s.count B * s.count d := by sorry
theorem insert_same {d : Face} (h : d ≠ B) (p q : Word) : (positions d (p ++ d :: q)).Perm (p.count B :: positions d (p ++ q)) := by sorry
theorem insert_other {d e : Face} (hb : e ≠ B) (hd : e ≠ d) (p q : Word) : positions d (p ++ e :: q) = positions d (p ++ q) := by sorry
theorem cut {s : Word} {a k : Nat} (ha : a ≤ s.count B) (hl : lo (positions C s) a ≤ k) (hu : k ≤ hi (positions C s) a) : ∃ p q : Word, s = p ++ q ∧ p.count B = a ∧ q.count C = k := by sorry
theorem row_bounds (z : Vec) (a : Nat) : lo z a ≤ hi z a := by sorry
theorem bounds (x z : Vec) : lower x z ≤ upper x z := by sorry
theorem seed {n : Nat} {z : Vec} (bz : Box n z) : ∃ s : Word, s.count B = n ∧ (positions C s).Perm z ∧ (positions A s).Perm [] ∧ wins C A s = 0 := by sorry
theorem add_wins (p q : Word) : wins C A (p ++ A :: q) = wins C A (p ++ q) + q.count C := by sorry
theorem at_slots {n t : Nat} {x z : Vec} (bx : Box n x) (bz : Box n z) (low : lower x z ≤ t) (high : t ≤ upper x z) : ∃ s : Word, s.count B = n ∧ (positions C s).Perm z ∧ (positions A s).Perm x ∧ wins C A s = t := by sorry
theorem interval {n t : Nat} {x z : Vec} (bx : Box n x) (bz : Box n z) (low : lower x z ≤ t) (high : t ≤ upper x z) : ∃ s : Word, s.count A = x.length ∧ s.count B = n ∧ s.count C = z.length ∧ wins A B s = x.sum ∧ wins B C s + z.sum = n * z.length ∧ wins C A s = t := by sorry
theorem positions_box (s : Word) (d : Face) : Box (s.count B) (positions d s) := by sorry
theorem add_low_c (x z : Vec) : lower x (0 :: z) = lower x z ∧ upper x z ≤ upper x (0 :: z) := by sorry
theorem positions_bounds (s : Word) : lower (positions A s) (positions C s) ≤ wins C A s ∧ wins C A s ≤ upper (positions A s) (positions C s) := by sorry
theorem fixed_iff {n t : Nat} {x z : Vec} : (∃ s : Word, s.count B = n ∧ (positions C s).Perm z ∧ (positions A s).Perm x ∧ wins C A s = t) ↔ Box n x ∧ Box n z ∧ lower x z ≤ t ∧ t ≤ upper x z := by sorry
end Construct
theorem slots_realize {n w : Nat} {x z : Vec} (lx : x.length = n) (lz : z.length = n) (bx : Box n x) (bz : Box n z) (sx : x.sum = w) (sz : w + z.sum = n*n) (low : lower x z ≤ w) (high : w ≤ upper x z) : Attain n w := by sorry
end Dice
end
section -- Recurrence
namespace Dice
def someLe (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n + 1 => f (n + 1) || someLe f n
theorem someLe_iff (f : Nat → Bool) (n : Nat) : someLe f n = true ↔ ∃ i ≤ n, f i = true := by sorry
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
theorem strip_length (x : Vec) : (strip x).length ≤ x.length := by sorry
theorem strip_sum (x : Vec) : x.sum = (strip x).sum + (strip x).length := by sorry
theorem strip_box {k : Nat} {x : Vec} (h : Box (k+1) x) : Box k (strip x) := by sorry
theorem sum_le_box {k : Nat} {x : Vec} (h : Box k x) : x.sum ≤ k*x.length := by sorry
theorem strip_bound {k : Nat} {x : Vec} (h : Box (k+1) x) : (strip x).length ≤ x.sum ∧ x.sum ≤ (k+1)*(strip x).length := by sorry
theorem hi_zero (z : Vec) : hi z 0 = z.length := by sorry
theorem hi_succ (z : Vec) (b : Nat) : hi z (b+1) = hi (strip z) b := by sorry
theorem strip_upper (x z : Vec) : upper x z = upper (strip x) (strip z) + (x.length - (strip x).length)*z.length := by sorry
theorem upper_bound (x z : Vec) : upper x z ≤ x.length*z.length := by sorry
def pad (m : Nat) (x : Vec) : Vec := List.replicate m 0 ++ x.map Nat.succ
theorem pad_length (m : Nat) (x : Vec) : (pad m x).length = m + x.length := by sorry
theorem strip_pad (m : Nat) (x : Vec) : strip (pad m x) = x := by sorry
theorem pad_box {k : Nat} {x : Vec} (h : Box k x) (m : Nat) : Box (k+1) (pad m x) := by sorry
theorem zeros_box (a : Nat) : Box 0 (pad a []) := by sorry
theorem slotsDP_iff {k a c s t u : Nat} : slotsDP k a c s t u = true ↔ ∃ x z : Vec, x.length = a ∧ z.length = c ∧ Box k x ∧ Box k z ∧ x.sum = s ∧ z.sum = t ∧ u ≤ upper x z := by sorry
theorem slotsDP_six_22 : slotsDP 6 6 6 22 14 22 = false := by sorry
end Dice
end
section -- Balanced
namespace Dice
def flat (a q r : Nat) : Vec :=
  List.replicate (a-r) q ++ List.replicate r (q+1)
theorem sum_copies (n b : Nat) : (List.replicate n b).sum = n*b := by sorry
theorem flat_spec {a q r k : Nat} (ha : 0 < a) (hr : r < a) (hs : a*q + r ≤ a*k) : (flat a q r).length = a ∧ Box k (flat a q r) ∧ (flat a q r).sum = a*q + r := by sorry
theorem flat_lower {p q : Nat} (hp : p ≤ q) (a c r u : Nat) : lower (flat a q r) (flat c p u) = if p = q then (a-r)*u else 0 := by sorry
theorem four_product (x y : Nat) : 4*x*y ≤ (x+y)*(x+y) := by sorry
theorem quarter_bound {a c r u : Nat} (ha : 0 < a) (hr : r ≤ a) (h : a*u ≤ c*r) : 4*((a-r)*u) ≤ a*c := by sorry
theorem central_pair {k a c s t : Nat} (ha : 0 < a) (hc : 0 < c) (hs : s ≤ a*k) (ht : t ≤ c*k) (h : a*t ≤ c*s) : ∃ x z : Vec, x.length = a ∧ z.length = c ∧ Box k x ∧ Box k z ∧ x.sum = s ∧ z.sum = t ∧ 4 * lower x z ≤ a*c := by sorry
end Dice
end
section -- Fibre
namespace Dice
open Face Transfer
def Scores (a k c p q r : Nat) : Prop :=
  ∃ w : Word, w.count A = a ∧ w.count B = k ∧ w.count C = c ∧
    wins A B w = p ∧ wins B C w = q ∧ wins C A w = r
theorem interpolate {k u : Nat} {x z y v : Vec} (bx : Box k x) (bz : Box k z) (by' : Box k y) (bv : Box k v) (la : x.length = y.length) (lc : z.length = v.length) (sa : x.sum = y.sum) (sc : z.sum = v.sum) (high : u ≤ upper x z) (low : lower y v ≤ u) : ∃ d e : Vec, d.length = x.length ∧ e.length = z.length ∧ Box k d ∧ Box k e ∧ d.sum = x.sum ∧ e.sum = z.sum ∧ lower d e ≤ u ∧ u ≤ upper d e := by sorry
theorem scores_iff {a k c p q r : Nat} : Scores a k c p q r ↔ q ≤ k*c ∧ r ≤ a*c ∧ slotsDP k a c p (k*c-q) r = true ∧ slotsDP k c a (k*c-q) p (a*c-r) = true := by sorry
theorem fibre_interval {a k c p q r₀ r r₁ : Nat} (h₀ : Scores a k c p q r₀) (h₁ : Scores a k c p q r₁) (l : r₀ ≤ r) (h : r ≤ r₁) : Scores a k c p q r := by sorry
theorem sum_bound {n : Nat} {x : Vec} (b : Box n x) : x.sum ≤ x.length*n := by sorry
theorem one_sided {a k c p q r : Nat} (ha : 0 < a) (hc : 0 < c) (avg : a*(k*c-q) ≤ c*p) (quarter : a*c ≤ 4*r) : Scores a k c p q r ↔ q ≤ k*c ∧ slotsDP k a c p (k*c-q) r = true := by sorry
theorem dominated {a k c p q r : Nat} (ha : 0 < a) (hc : 0 < c) (avg : a*(k*c-q) ≤ c*p) (quarter : a*c ≤ 4*r) : Scores a k c p q r ↔ ∃ x z : Vec, x.length = a ∧ z.length = c ∧ Box k x ∧ Box k z ∧ p ≤ x.sum ∧ q + z.sum ≤ k*c ∧ r ≤ upper x z := by sorry
theorem down_closed {a k c p q r P Q R : Nat} (ha : 0 < a) (hc : 0 < c) (avg : a*(k*c-q) ≤ c*p) (quarter : a*c ≤ 4*r) (hp : p ≤ P) (hq : q ≤ Q) (hr : r ≤ R) (h : Scores a k c P Q R) : Scores a k c p q r := by sorry
end Dice
end
section -- Six
namespace Dice
theorem two_steps (z : Vec) {j k : Nat} (h : j ≤ k) : j * hi z j + (k-j) * hi z k ≤ z.sum := by sorry
theorem rect (z : Vec) (j : Nat) : j * hi z j ≤ z.sum := by sorry
theorem line_sum {x z : Vec} (bx : Box 6 x) {a b c : Nat} (h : ∀ j ≤ 6, a * hi z j + b * j ≤ c) : a * upper x z + b * x.sum ≤ c * x.length := by sorry
theorem six_indices {j : Nat} (hj : j ≤ 6) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by sorry
theorem six_obstruction {x z : Vec} (lx : x.length = 6) (lz : z.length = 6) (bx : Box 6 x) (sx : 22 ≤ x.sum) (sz : z.sum ≤ 14) : upper x z < 22 := by sorry
theorem six_infeasible : ¬ Feasible 6 22 := by sorry
end Dice
end
section -- Spectrum
namespace Dice
open Face
def testScore (n w : Nat) : Bool :=
  decide (w ≤ n*n) && slotsDP n n n w (n*n-w) w
def scan (n : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => if testScore n (w+1) then w+1 else scan n w
def endpoint (n : Nat) : Nat := scan n (n*n)
theorem scan_spec (n m : Nat) : scan n m ≤ m ∧ (scan n m = 0 ∨ testScore n (scan n m) = true) ∧ ∀ w ≤ m, testScore n w = true → w ≤ scan n m := by sorry
theorem equal_scores {n w : Nat} : Attain n w ↔ Scores n n n w w w := by sorry
theorem test_iff {n w : Nat} (hn : 0 < n) (h : n*n ≤ 2*w) : testScore n w = true ↔ Attain n w := by sorry
theorem feasible_iff {n w : Nat} (hn : 0 < n) (h : n*n ≤ 2*w) : Feasible n w ↔ Attain n w := by sorry
theorem feasible_mono {n w v : Nat} (h : Feasible n w) (l : v ≤ w) : Feasible n v := by sorry
theorem maximin {n w : Nat} (hn : 0 < n) (h : n*n ≤ 2*w) : Attain n w ↔ ∃ p q r, Scores n n n p q r ∧ w ≤ p ∧ w ≤ q ∧ w ≤ r := by sorry
theorem spectrum_iff {n w : Nat} (hn : 0 < n) : Spectrum n w ↔ n*n < 2*w ∧ w ≤ endpoint n := by sorry
theorem endpoint_spec {n : Nat} (hn : 3 ≤ n) : Spectrum n (endpoint n) ∧ (∀ p q r, Scores n n n p q r → min p (min q r) ≤ endpoint n) := by sorry
theorem nonempty_iff {n : Nat} : (∃ w, Spectrum n w) ↔ 3 ≤ n := by sorry
theorem spectrum_six_iff {w : Nat} : Spectrum 6 w ↔ 19 ≤ w ∧ w ≤ 21 := by sorry
theorem quarter_sharp : Scores 2 1 2 1 1 1 ∧ ¬ Scores 2 1 2 1 1 0 := by sorry
end Dice
end
section -- Chord
namespace Dice
theorem excess {x : Vec} {f : Nat → Nat} {t k : Nat} (h : x.length * k < t * (x.map f).sum) : (x.map fun a => k - t * f a).sum < (x.map fun a => t * f a - k).sum := by sorry
theorem rectangle_sum (x y : Vec) (f g r s : Nat → Nat) (bound : ∀ a ∈ x, ∀ b ∈ y, f a * g b ≤ r a * s b) : (x.map f).sum * (y.map g).sum ≤ (x.map r).sum * (y.map s).sum := by sorry
theorem triple_cost (z : Vec) {a i j : Nat} (ai : a ≤ i) (ij : i ≤ j) : a * hi z a + (i-a) * hi z i + (j-i) * hi z j ≤ z.sum := by sorry
theorem pair_cost (z : Vec) {i j : Nat} (h : i ≤ j) : i * hi z i + (j-i) * hi z j ≤ z.sum := by sorry
theorem pick_points {x z : Vec} {w t k : Nat} (sx : w ≤ x.sum) (u : w ≤ upper x z) (h : x.length*k < t*w) : (∃ a ∈ x, k < t*a ∧ k < t*hi z a) ∨ (∃ a ∈ x, ∃ b ∈ x, t*a ≤ k ∧ k < t*b ∧ k < t*hi z a ∧ t*hi z b ≤ k ∧ (k-t*a) * (k-t*hi z b) < (t*b-k) * (t*hi z a-k)) := by sorry
theorem feasible_chord {n w t k : Nat} (f : Feasible n w) (h : n*k < t*w) : (∃ j H : Nat, k < j ∧ k < H ∧ j ≤ t*n ∧ H ≤ t*n ∧ j*H + t*t*w ≤ (t*n)*(t*n)) ∨ (∃ i j H K : Nat, i ≤ k ∧ k < j ∧ k < H ∧ K ≤ k ∧ j ≤ t*n ∧ H ≤ t*n ∧ (k-i)*(k-K) < (j-k)*(H-k) ∧ i*H + (j-i)*K + t*t*w ≤ (t*n)*(t*n)) := by sorry
def Cover (n k i j H K : Nat) : Prop :=
  ∃ x : List (Nat × Nat), x.length = n ∧ n*k < (x.map Prod.fst).sum ∧
    n*k < (x.map Prod.snd).sum ∧ ∀ p ∈ x, p.1 ≤ n ∧ p.2 ≤ n ∧
    i*H + (j-i)*K + (p.1-i)*(p.2-K) + (p.1-j)*p.2 < n*(n-k)
theorem falling (z : Vec) {a b : Nat} (h : a ≤ b) : hi z b ≤ hi z a := by sorry
theorem third_cost (z : Vec) {i j : Nat} (ij : i ≤ j) (a : Nat) : i * hi z i + (j-i) * hi z j + (a-i)*(hi z a-hi z j) + (a-j)*hi z a + (hi z a-hi z i)*a ≤ z.sum := by sorry
theorem feasible_cover {n w k : Nat} (f : Feasible n w) (h : n*k < w) : (∃ j H : Nat, k < j ∧ k < H ∧ j ≤ n ∧ H ≤ n ∧ j*H < n*(n-k)) ∨ (∃ i j H K : Nat, i ≤ k ∧ k < j ∧ k < H ∧ K ≤ k ∧ j ≤ n ∧ H ≤ n ∧ (k-i)*(k-K) < (j-k)*(H-k) ∧ i*H+(j-i)*K < n*(n-k) ∧ Cover n k i j H K ∧ Cover n k K H j i) := by sorry
end Dice
end
section -- Split
namespace Dice
theorem point_lines {n i j K x y s : Nat} (hx : x ≤ n) (hy : y ≤ n) (he : (x-i)*(y-K) + (x-j)*y ≤ s) (hs : s+1+K ≤ n) (ht : s+(n-j) ≤ K) : (K < y → x+y ≤ n+i) ∧ (y ≤ K → x+y ≤ j+K) := by sorry
theorem count_lines (xs : List (Nat × Nat)) {n i j K : Nat} (hk : K ≤ n) (lines : ∀ p ∈ xs, p.2 ≤ n ∧ (K < p.2 → p.1+p.2 ≤ n+i) ∧ (p.2 ≤ K → p.1+p.2 ≤ j+K)) : ∃ r, (xs.map Prod.snd).sum + r*(n-K) ≤ xs.length*n ∧ (xs.map Prod.fst).sum + (xs.map Prod.snd).sum + r*(n+i) ≤ xs.length*(n+i) + r*(j+K) := by sorry
theorem integral_cut {k D R r : Nat} (lo : k ≤ D+1) (hi : D ≤ k+2) (eq : D+R = 2*k) (loss : r*D+2 < k*k+k) : r ≤ R := by sorry
theorem split_limit {n k i j K r S : Nat} (l : 30 ≤ n-k) (g : 3*(n-k) < 2*k) (e : n*(n-k) = k*k+S) (small : S+2 ≤ k) (le : j ≤ n) (case' : (i+K=n-k ∧ i+(n-j)=1) ∨ (i+K=n-k+1 ∧ i+(n-j)=3)) (h : r*(n-K) < n*(n-k)) : n*(n+i) + r*(j+K) ≤ 2*(n*k) + r*(n+i) := by sorry
theorem split_impossible {n k i j K S : Nat} (l : 30 ≤ n-k) (g : 3*(n-k) < 2*k) (e : n*(n-k) = k*k+S) (small : S+2 ≤ k) (hij : i ≤ j) (le : j ≤ n) (case' : (i+K=n-k ∧ i+(n-j)=1) ∨ (i+K=n-k+1 ∧ i+(n-j)=3)) (cost : i*n+(j-i)*K < n*(n-k)) (c : Cover n k i j n K) : False := by sorry
def diagonalTest (n k i j H K : Nat) : Bool :=
  let s := n*(n-k) - (i*H+(j-i)*K) - 1
  let R := (n*(n-k)-1)/(n-K)
  decide (s+1+K ≤ n ∧ s+(n-j) ≤ K ∧ n+i ≤ j+K ∧
    n*(n+i) + R*(j+K) ≤ 2*(n*k) + R*(n+i) + 1)
theorem diagonal_excludes {n k i j H K : Nat} (kn : k < n) (hk : K ≤ k) (ok : diagonalTest n k i j H K = true) (c : Cover n k i j H K) : False := by sorry
end Dice
end
section -- Area
namespace Dice
theorem taller {n k i j H K : Nat} (h1 : i ≤ k) (h2 : k < j) (h3 : j ≤ H) (h4 : K ≤ k) (h6 : H ≤ n) (h7 : (k-i)*(k-K) < (j-k)*(H-k)) : k*(k*k) + (j-k)*(k*k) < k*(i*H + (j-i)*K) + (j-k)*((n-k)*(k+(j-k))) := by sorry
theorem chord_area {n k i j H K : Nat}
    (h1 : i ≤ k) (h2 : k < j) (h3 : k < H) (h4 : K ≤ k)
    (h5 : j ≤ n) (h6 : H ≤ n) (h7 : (k-i)*(k-K) < (j-k)*(H-k)) :
    let d := min (j-k) (H-k)
    k*(k*k) + d*(k*k) < k*(i*H + (j-i)*K) + d*((n-k)*(k+d)) := by sorry
end Dice
end
section -- Lattice
namespace Dice.Lattice
open Face
def den (a k c : Nat) : Nat := Nat.gcd (a*k) (Nat.gcd (k*c) (a*c))
def Strict (a k c p q r : Nat) : Prop :=
  a*k < 2*p ∧ p*(k*c) = q*(a*k) ∧ p*(a*c) = r*(a*k)
def At (a k c i p q r : Nat) : Prop :=
  den a k c * p = i*(a*k) ∧ den a k c * q = i*(k*c) ∧ den a k c * r = i*(a*c)
def Dominates (a k c i : Nat) : Prop :=
  ∃ p q r, Scores a k c p q r ∧
    i*(a*k) ≤ den a k c * p ∧ i*(k*c) ≤ den a k c * q ∧ i*(a*c) ≤ den a k c * r
theorem pos {a k c : Nat} (ha : 0 < a) (hk : 0 < k) : 0 < den a k c := by sorry
theorem transfer_ratio {u v p q i g : Nat} (hu : 0 < u) (e : p*v = q*u) (h : g*p = i*u) : g*q = i*v := by sorry
theorem equal_ratios {u v p q i g : Nat} (hg : 0 < g) (h : g*p = i*u) (h' : g*q = i*v) : p*v = q*u := by sorry
theorem strict_half {u p i g : Nat} (e : g*p = i*u) (h : g < 2*i) (hu : 0 < u) : u < 2*p := by sorry
theorem strict_iff {a k c p q r : Nat} (ha : 0 < a) (hk : 0 < k) : Strict a k c p q r ↔ ∃ i, den a k c < 2*i ∧ At a k c i p q r := by sorry
theorem bounds {a k c p q r : Nat} (h : Scores a k c p q r) : p ≤ a*k ∧ q ≤ k*c ∧ r ≤ a*c := by sorry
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
theorem greatest_iff (P : Nat → Prop) [DecidablePred P] (base : P 0) (down : ∀ i j, i ≤ j → P j → P i) (i n : Nat) : i ≤ greatest P n ↔ i ≤ n ∧ P i := by sorry
def endpoint (a k c : Nat) : Nat :=
  greatest (Dominates a k c) (den a k c)
theorem endpoint_iff {a k c i : Nat} : i ≤ endpoint a k c ↔ i ≤ den a k c ∧ Dominates a k c i := by sorry
theorem exact_score {g u i P : Nat} (hg : 0 < g) (d : g ∣ u) (h : i*u ≤ g*P) : ∃ p ≤ P, g*p = i*u := by sorry
theorem at_iff {a k c i : Nat} (ha : 0 < a) (hk : 0 < k) (hc : 0 < c) (h : den a k c < 2*i) : (∃ p q r, Scores a k c p q r ∧ At a k c i p q r) ↔ i ≤ endpoint a k c := by sorry
theorem spectrum_iff {a k c p q r : Nat} (ha : 0 < a) (hk : 0 < k) (hc : 0 < c) : Scores a k c p q r ∧ Strict a k c p q r ↔ ∃ i, den a k c < 2*i ∧ i ≤ endpoint a k c ∧ At a k c i p q r := by sorry
theorem rate_iff {a k c m d : Nat} (ha : 0 < a) (hk : 0 < k) (hc : 0 < c) (hd : 0 < d) : (d < 2*m ∧ ∃ p q r, Scores a k c p q r ∧ d*p = m*(a*k) ∧ d*q = m*(k*c) ∧ d*r = m*(a*c)) ↔ ∃ i, den a k c < 2*i ∧ i ≤ endpoint a k c ∧ m*den a k c = i*d := by sorry
end Dice.Lattice
end
section -- Interfaces
namespace Dice
open Face
theorem maximum_minimum {n : Nat} (hn : 0 < n) : (∃ p q r, Scores n n n p q r ∧ min p (min q r) = endpoint n) ∧ ∀ p q r, Scores n n n p q r → min p (min q r) ≤ endpoint n := by sorry
theorem column_area {n : Nat} {z : Vec} (bz : Box n z) : ((List.range n).map (fun j => hi z (j+1))).sum = z.sum := by sorry
theorem diagram_iff {n w : Nat} : Feasible n w ↔ ∃ p q r, Scores n n n p q r ∧ w ≤ p ∧ w ≤ q ∧ w ≤ r := by sorry
theorem average_chord {x z : Vec} {t k : Nat} (_dt : 0 < t) (hx : x.length*k < t*x.sum) (hy : x.length*k < t*upper x z) : (∃ a ∈ x, k < t*a ∧ k < t*hi z a) ∨ (∃ a ∈ x, ∃ b ∈ x, t*a ≤ k ∧ k < t*b ∧ k < t*hi z a ∧ t*hi z b ≤ k ∧ (k-t*a)*(k-t*hi z b) < (t*b-k)*(t*hi z a-k)) := by sorry
theorem line_totals (xs : List (Nat × Nat)) {n i j K : Nat} (hk : K ≤ n)
    (lines : ∀ p ∈ xs, p.2 ≤ n ∧ (K < p.2 → p.1+p.2 ≤ n+i) ∧
      (p.2 ≤ K → p.1+p.2 ≤ j+K)) :
    let r := xs.countP (fun p => decide (p.2 ≤ K))
    (xs.map Prod.snd).sum + r*(n-K) ≤ xs.length*n ∧
      (xs.map Prod.fst).sum + (xs.map Prod.snd).sum + r*(n+i) ≤
        xs.length*(n+i) + r*(j+K) := by sorry
theorem count_step {n k i j H K s : Nat} {xs : List (Nat × Nat)}
    (len : xs.length = n) (hk : K ≤ n) (sx : n*k < (xs.map Prod.fst).sum)
    (sy : n*k < (xs.map Prod.snd).sum)
    (extra : ∀ p ∈ xs, p.1 ≤ n ∧ p.2 ≤ n ∧
       i*H+(j-i)*K + (p.1-i)*(p.2-K)+(p.1-j)*p.2 < n*(n-k))
    (budget : s+1+(i*H+(j-i)*K)=n*(n-k)) (hs : s+1+K ≤ n) (hm : s+(n-j) ≤ K) :
    let r := xs.countP (fun p => decide (p.2 ≤ K))
    let total := (xs.map Prod.fst).sum + (xs.map Prod.snd).sum
    r*(n-K) < n*(n-k) ∧ 2*(n*k)+2 ≤ total ∧
      total + r*(n+i) ≤ n*(n+i)+r*(j+K) := by sorry
theorem all_pairs (x y : Face) (s : Word) : wins x y s + wins y x s + (if x=y then s.count x else 0) = s.count x * s.count y := by sorry
theorem scattered_pairs {a b c p q r : Nat} {u v : Word} (hu : u.count A=a ∧ u.count B=b ∧ u.count C=c ∧ wins A B u=p ∧ wins B C u=q ∧ wins C A u=r) (hv : v.count A=a ∧ v.count B=b ∧ v.count C=c ∧ wins A B v=p ∧ wins B C v=q ∧ wins C A v=r) (x y : Face) : wins x y u = wins x y v := by sorry
theorem displayed_words : Realizes 3 5 [A,C,B,B,A,C,C,B,A] ∧ Realizes 4 9 [A,B,A,C,C,C,B,B,B,A,C,A] ∧ Realizes 6 21 [A,A,C,C,C,B,B,B,A,C,B,B,B,A,A,A,C,C] := by sorry
end Dice
end
section -- Prefix
namespace Dice
open Face
def extendScore (c v : Nat) := if v = 0 then 0 else v+c
def best (a k c p q : Nat) : Nat :=
  max (if a+k+c = 0 ∧ p = 0 ∧ q = 0 then 1 else 0)
    (max (if 0 < a then extendScore c (best (a-1) k c p q) else 0)
      (max (if 0 < k ∧ a ≤ p then best a (k-1) c (p-a) q else 0)
           (if 0 < c ∧ k ≤ q then best a k (c-1) p (q-k) else 0)))
termination_by a+k+c
decreasing_by all_goals omega
def reached (a k c p q r : Nat) : Prop :=
  ∃ R, Scores a k c p q R ∧ r ≤ R
theorem reached_step (a k c p q r : Nat) : reached a k c p q r ↔ ((a+k+c = 0 ∧ p = 0 ∧ q = 0) ∧ r < 1) ∨ (0 < a ∧ reached (a-1) k c p q (r-c)) ∨ ((0 < k ∧ a ≤ p) ∧ reached a (k-1) c (p-a) q r) ∨ ((0 < c ∧ k ≤ q) ∧ reached a k (c-1) p (q-k) r) := by sorry
theorem lt_maximum (r i j : Nat) : r < max i j ↔ r < i ∨ r < j := by sorry
theorem lt_guard (r v : Nat) (P : Prop) [Decidable P] : r < (if P then v else 0) ↔ P ∧ r < v := by sorry
theorem lt_extend (r c v : Nat) : r < extendScore c v ↔ r-c < v := by sorry
theorem best_spec {a k c p q r : Nat} : r < best a k c p q ↔ ∃ R, Scores a k c p q R ∧ r ≤ R := by sorry
theorem wins_snoc (x y d : Face) (w : Word) : wins x y (w ++ [d]) = wins x y w + if d = x then w.count y else 0 := by sorry
theorem reverse_count {x y : Face} (h : x ≠ y) (w : Word) : wins x y w + wins x y w.reverse = w.count x * w.count y := by sorry
theorem scores_reverse {a k c p q r : Nat} (h : Scores a k c p q r) : Scores a k c (a*k-p) (k*c-q) (a*c-r) := by sorry
theorem scores_best_iff {a k c p q r : Nat} (hp : p ≤ a*k) (hq : q ≤ k*c) (hr : r ≤ a*c) : Scores a k c p q r ↔ r < best a k c p q ∧ a*c-r < best a k c (a*k-p) (k*c-q) := by sorry
end Dice
end
section -- Trace
namespace Dice.Trace
open Face
def fits (a b c p q r : Nat) : Bool :=
  decide (p ≤ a*b ∧ q ≤ b*c ∧ r ≤ a*c ∧ r < best a b c p q ∧
    a*c-r < best a b c (a*b-p) (b*c-q))
theorem fits_iff {a b c p q r : Nat} : fits a b c p q r = true ↔ Scores a b c p q r := by sorry
theorem first_iff {a b c p q r : Nat} (len : 0 < a+b+c) : fits a b c p q r = true ↔ (0 < a ∧ c ≤ r ∧ fits (a-1) b c p q (r-c) = true) ∨ (0 < b ∧ a ≤ p ∧ fits a (b-1) c (p-a) q r = true) ∨ (0 < c ∧ b ≤ q ∧ fits a b (c-1) p (q-b) r = true) := by sorry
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
    wins A B w = p ∧ wins B C w = q ∧ wins C A w = r := by sorry
theorem endpoint_table {a b c i : Nat} : i ≤ Lattice.endpoint a b c ↔ i ≤ Lattice.den a b c ∧ ∃ p ≤ a*b, ∃ q ≤ b*c, ∃ r, best a b c p q = r+1 ∧ i*(a*b) ≤ Lattice.den a b c * p ∧ i*(b*c) ≤ Lattice.den a b c * q ∧ i*(a*c) ≤ Lattice.den a b c * r := by sorry
end Dice.Trace
end
section -- Work
namespace Dice.Work
def cell (t : Nat → Nat → Nat → Nat → Nat → Nat) (a b c p q : Nat) : Nat × Nat :=
  let base := if a+b+c = 0 ∧ p = 0 ∧ q = 0 then 1 else 0
  let x := if 0 < a then
    let v := t (a-1) b c p q
    (if v = 0 then 0 else v+c, 5)
    else (0,1)
  let y := if 0 < b ∧ a ≤ p then (t a (b-1) c (p-a) q, 6) else (0,3)
  let z := if 0 < c ∧ b ≤ q then (t a b (c-1) p (q-b), 6) else (0,3)
  (max base (max x.1 (max y.1 z.1)), 12+x.2+y.2+z.2)
theorem cell_charge (t : Nat → Nat → Nat → Nat → Nat → Nat) (a b c p q : Nat) : (cell t a b c p q).2 ≤ 29 := by sorry
theorem cell_sound (t : Nat → Nat → Nat → Nat → Nat → Nat) {N a b c p q : Nat} (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (hp : p ≤ N*N) (hq : q ≤ N*N) (prev : ∀ x y z i j, x ≤ N → y ≤ N → z ≤ N → i ≤ N*N → j ≤ N*N → x+y+z < a+b+c → t x y z i j = best x y z i j) : (cell t a b c p q).1 = best a b c p q := by sorry
theorem stored {a b c p q : Nat} : best a b c p q ≤ a*c+1 := by sorry
theorem word_bits {a b c p q N : Nat} (ha : a ≤ N) (hc : c ≤ N) : best a b c p q < 2^(2*((N+2).log2+1)) := by sorry
theorem grid_index {g i u : Nat} (d : g ∣ u) (hi : i ≤ g) : i*(u/g) ≤ u ∧ g*(i*(u/g)) = i*u := by sorry
theorem grid_test {N a b c g i : Nat}
    (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N)
    (d₁ : g ∣ a*b) (d₂ : g ∣ b*c) (d₃ : g ∣ a*c) (h : g < 2*i) (hi : i ≤ g) :
    let p := i*(a*b/g)
    let q := i*(b*c/g)
    let r := i*(a*c/g)
    p ≤ N*N ∧ q ≤ N*N ∧ r ≤ N*N ∧ (r < best a b c p q ↔ Scores a b c p q r) := by sorry
def bill (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => bill f n + f n
theorem bill_bound {f : Nat → Nat} {k : Nat} (n : Nat) (h : ∀ i, f i ≤ k) : bill f n ≤ n*k := by sorry
def budget (N g : Nat) : Nat :=
  bill (fun a => bill (fun b => bill (fun c => bill (fun p => bill
    (fun q => (cell best a b c p q).2) (N*N+1)) (N*N+1)) (N+1)) (N+1)) (N+1) + 12*g
theorem total {N a b g : Nat} (ap : 0 < a) (bp : 0 < b) (ha : a ≤ N) (hb : b ≤ N) (d : g ∣ a*b) : g ≤ N*N ∧ budget N g ≤ 940*N^7 := by sorry
end Dice.Work
end
section -- Shape
namespace Dice
theorem short_chord {n k i j H K : Nat} (hl : 30 ≤ n-k) (hg : 3*(n-k) < 2*k) (h1 : i ≤ k) (h2 : k < j) (h3 : j ≤ H) (h4 : K ≤ k) (h5 : H ≤ n) (h7 : (k-i)*(k-K) < (j-k)*(H-k)) (cost : i*H+(j-i)*K + 2 < k*k+k) : 3 ≤ j-k := by sorry
theorem end_chord {n k S i j H K : Nat} (hl : 30 ≤ n-k) (hg : 3*(n-k) < 2*k) (hu : 8*k < 13*(n-k)) (he : n*(n-k) = k*k+S) (hs : S+2 ≤ k) (h1 : i ≤ k) (h2 : k < j) (h3 : j ≤ H) (h4 : K ≤ k) (h5 : H ≤ n) (h7 : (k-i)*(k-K) < (j-k)*(H-k)) (cost : i*H+(j-i)*K < n*(n-k)) : n-j ≤ 4 := by sorry
theorem chord_height {n k S i j H K : Nat} (hl : 30 ≤ n-k) (hu : 8*k < 13*(n-k)) (he : n*(n-k) = k*k+S) (hs : S+2 ≤ k) (h1 : i ≤ k) (h2 : k < j) (h3 : j ≤ H) (h4 : K ≤ k) (h5 : H ≤ n) (h7 : (k-i)*(k-K) < (j-k)*(H-k)) (cost : i*H+(j-i)*K < n*(n-k)) (hw : n-j ≤ 4) : H=n ∧ ∃ p, i+K=n-k+p ∧ p ≤ 1 ∧ n*p < (i+(n-j))*K ∧ i*K+(n-k)*(n-j) < k*p+S := by sorry
theorem small_left {l m k S i K p : Nat} (hl : 30 ≤ l) (hg : 3*l < 2*k) (hu : 8*k < 13*l) (hs : S+2 ≤ k) (hw : m ≤ 4) (ht : m = 0 → i ≤ K) (sum : i+K=l+p) (hp : p ≤ 1) (area : (k+l)*p < (i+m)*K) (chord : i*K+l*m < k*p+S) : i ≤ 3 := by sorry
theorem shape_sorted {n k S i j H K : Nat} (hl : 30 ≤ n-k) (hg : 3*(n-k) < 2*k) (hu : 8*k < 13*(n-k)) (he : n*(n-k) = k*k+S) (hs : S+2 ≤ k) (h1 : i ≤ k) (h2 : k < j) (h3 : j ≤ H) (h4 : K ≤ k) (h5 : H ≤ n) (h7 : (k-i)*(k-K) < (j-k)*(H-k)) (cost : i*H+(j-i)*K < n*(n-k)) (ht : j = H → i ≤ K) : H=n ∧ ((i+K=n-k ∧ i+(n-j)=1) ∨ (i+K=n-k+1 ∧ i+(n-j)=3)) := by sorry
end Dice
end
section -- Rectangle
namespace Dice
theorem rectangle {n k a b c : Nat} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) (h₁ : n*k < a*b) (h₂ : n*k + c*b < n*n) (h₃ : n*k + a*(n-c) < n*n) : Feasible n (n*k+1) := by sorry
theorem narrow_cases {n k S : Nat} (hn : 3 ≤ n) (e : n*n = k*k+n*k+S) (hs : k ≤ S+1) (hs' : S ≤ k) (lt : 2*n < 3*k+7) : n = 15 := by sorry
theorem beats_floor {n k S : Nat} (hn : 3 ≤ n) (e : n*n = k*k+n*k+S) (hs : k ≤ S+1) (h15 : n ≠ 15) (hu : n*n < (k+1)*(k+1)+n*(k+1)) : n*k < endpoint n := by sorry
end Dice
end
section -- Tiny
namespace Dice
theorem fifteen_line {i j H K : Nat} (a b c : Nat) (cov : Cover 15 9 i j H K) (h : j ≤ H) (line : ∀ x y : Fin 16, i*j + (j-i)*K + (x.val-i)*(y.val-K) + (x.val-j)*y.val < 90 → a*x.val + y.val ≤ b + (if y.val ≤ K then c else 0)) : ∃ r : Nat, (15-K)*r ≤ 89 ∧ a*136+136 ≤ b*15+c*r := by sorry
theorem fifteen_cover {i j H K : Nat} (opt : (i=0 ∧ j=11 ∧ K=8) ∨ (i=0 ∧ j=14 ∧ K=6) ∨ (i=1 ∧ j=15 ∧ K=5) ∨ (i=2 ∧ j=15 ∧ K=4)) (c : Cover 15 9 i j H K) (h : j ≤ H) : False := by sorry
end Dice
end
section -- Small
namespace Dice
def allTo (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | r+1 => f (r+1) && allTo f r
theorem allTo_get {f : Nat → Bool} {r a : Nat} (h : allTo f r = true) (ha : a ≤ r) : f a = true := by sorry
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
theorem small_ok : allTo (fun n => allTo (smallCheck n) n) 78 = true := by sorry
theorem small_excludes {n k i j H K : Nat} (hn : 3 ≤ n) (limit : n ≤ 78) (e : k*k+n*k ≤ n*n) (up : n*n < (k+1)*(k+1)+n*(k+1)) (s : n*n+2 ≤ k*k+n*k+k ∨ n=15) (h1 : i ≤ k) (h2 : k < j) (h3 : j ≤ H) (h4 : K ≤ k) (h5 : H ≤ n) (h7 : (k-i)*(k-K) < (j-k)*(H-k)) (cost : i*H+(j-i)*K < n*(n-k)) (ht : j = H → i ≤ K) (c : Cover n k i j H K) : False := by sorry
end Dice
end
section -- Pell
namespace Dice
theorem pell_pair (B : Nat) : ∃ Q P : Nat, B < Q ∧ 3*Q ≤ 5*P ∧ 50*P ≤ 31*Q ∧ Q*Q = P*P + Q*P + 1 := by sorry
theorem pell_large (B : Nat) : ∃ Q P : Nat, B < Q ∧ Q ≤ 2*P ∧ 3*P ≤ 2*Q ∧ Q*Q = P*P + Q*P + 1 := by sorry
theorem gap_witness {n k S : Nat} (hn : 1000 ≤ n) (hk : 50*k ≤ 31*n) (he : n*n = k*k + n*k + S) (hl : 59*n ≤ 100*S) : ∃ w : Nat, w*w + n*n*w ≤ n*n*(n*n) ∧ n ≤ 4*(w - n*k) := by sorry
theorem gap_sequence (B : Nat) : ∃ n k S w : Nat, B < n ∧ 1000 ≤ n ∧ n*n = k*k + n*k + S ∧ S + 2 ≤ k ∧ w*w + n*n*w ≤ n*n*(n*n) ∧ n ≤ 4*(w - n*k) := by sorry
theorem zero_sequence (B : Nat) : ∃ n k : Nat, B < n ∧ 1000 ≤ n ∧ n*n = k*k + n*k + 1 ∧ n*n*(n*n) < (n*k+1)*(n*k+1)+n*n*(n*k+1) := by sorry
end Dice
end
section -- Endpoint
namespace Dice
def Golden (N k : Nat) : Prop :=
  k*k + N*k ≤ N*N ∧ N*N < (k+1)*(k+1) + N*(k+1)
theorem golden_exists (N : Nat) : ∃ k, Golden N k := by sorry
theorem Golden.top {N k w : Nat} (h : Golden N k) (e : w*w + N*w ≤ N*N) : w ≤ k := by sorry
theorem endpoint_feasible {n : Nat} (hn : 3 ≤ n) : Feasible n (endpoint n) := by sorry
theorem square_lower {n k : Nat} (hn : 3 ≤ n) (h : k*k+n*k ≤ n*n) : n*k ≤ endpoint n := by sorry
theorem no_chord_above {N k i j H K : Nat} (h1 : i ≤ k) (h2 : k < j) (h3 : k < H) (h4 : K ≤ k) (h5 : j ≤ N) (h6 : H ≤ N) (h7 : (k-i)*(k-K) < (j-k)*(H-k)) (he : N*(N-k) ≤ k*k) : k*k < i*H + (j-i)*K := by sorry
theorem feasible_golden {n w : Nat} (hn : 0 < n) (f : Feasible n w) : w*w + n*n*w ≤ n*n*(n*n) := by sorry
theorem endpoint_band {n k R : Nat} (hn : 3 ≤ n) (hk : Golden n k) (hr : Golden (n*n) R) : n*k ≤ endpoint n ∧ endpoint n ≤ R ∧ R < n*k+n := by sorry
theorem sorted_excluded {n k S i j H K : Nat} (hn : 3 ≤ n) (hk : Golden n k) (e : n*n=k*k+n*k+S) (s : S+2 ≤ k ∨ n=15) (h1 : i ≤ k) (h2 : k < j) (h3 : j ≤ H) (h4 : K ≤ k) (h5 : H ≤ n) (h7 : (k-i)*(k-K) < (j-k)*(H-k)) (cost : i*H+(j-i)*K < n*(n-k)) (ht : j = H → i ≤ K) (c : Cover n k i j H K) : False := by sorry
theorem plateau_iff {n k S : Nat} (hn : 3 ≤ n) (hk : Golden n k) (e : n*n=k*k+n*k+S) : endpoint n = n*k ↔ S+2 ≤ k ∨ n = 15 := by sorry
theorem endpoint_fifteen : endpoint 15 = 135 := by sorry
theorem linear_gap (B : Nat) : ∃ n R, B < n ∧ 3 ≤ n ∧ Golden (n*n) R ∧ n ≤ 4*(R-endpoint n) := by sorry
theorem zero_gap (B : Nat) : ∃ n R, B < n ∧ 3 ≤ n ∧ Golden (n*n) R ∧ R = endpoint n := by sorry
end Dice
end
section -- Family
namespace Dice
def f (x : Vec) (j : Nat) := x.countP fun i => decide (i ≤ j)
theorem upper_cons (x z : Vec) (j : Nat) : upper x (j::z) = f x j + upper x z := by sorry
theorem slopes {x : Vec} (lx : x.length = 4) (bx : Box 6 x) (sx : 15 ≤ x.sum) : (∀ j, f x j ≤ j) ∨ (∀ j, 5*f x j ≤ 5+3*j) := by sorry
theorem family_bound {x z : Vec} (lx : x.length = 4) (bx : Box 6 x) (sx : 15 ≤ x.sum) (hz : 0 < z.length) (sz : 4*z.sum ≤ 9*z.length) : 2*upper x z < 5*z.length := by sorry
theorem family_witness {m : Nat} (hm : 0 < m) : Scores 4 6 (6*m) 14 (21*m) (14*m) := by sorry
theorem family_iff {c p : Nat} (hc : 0 < c) : (∃ q r, Scores 4 6 c p q r ∧ Lattice.Strict 4 6 c p q r) ↔ (p = 13 ∧ 12 ∣ c) ∨ (p = 14 ∧ 6 ∣ c) := by sorry
end Dice
end
section -- Examples
namespace Dice
theorem bracket {n w : Nat} (pos : 3 ≤ n) (half : n*n < 2*w) (ok : testScore n w = true) (no : testScore n (w+1) = false) : endpoint n = w := by sorry
theorem example_three : endpoint 3 = 5 := by sorry
theorem example_four : endpoint 4 = 9 := by sorry
theorem example_five : endpoint 5 = 15 := by sorry
theorem example_six : endpoint 6 = 21 := by sorry
theorem example_seven : endpoint 7 = 29 := by sorry
theorem example_eight : endpoint 8 = 39 := by sorry
end Dice
theorem Dice.six_rounding : 22*22 + 22*36 < 36*36 ∧ 36*36 < 23*23 + 23*36 := by sorry
end
section -- Labels
namespace Dice
open Face
def encode {n : Nat} (owner : Fin n → Face) : Word := List.ofFn owner
theorem encoding {n : Nat} (w : Word) (h : w.length = n) : ∃ f : Fin n → Face, encode f = w ∧ ∀ g : Fin n → Face, encode g = w → g = f := by sorry
theorem word_length (w : Word) : w.length = w.count A + w.count B + w.count C := by sorry
def labels (d : Face) (start : Nat) : Word → List Nat
  | [] => []
  | h :: t =>
    let rest := labels d (start+1) t
    if h = d then start :: rest else rest
theorem labels_length (d : Face) (s : Nat) (w : Word) : (labels d s w).length = w.count d := by sorry
theorem labels_ge (d : Face) (s : Nat) (w : Word) : ∀ a ∈ labels d s w, s ≤ a := by sorry
def pairs (xs ys : List Nat) : Nat :=
  (ys.map fun y => xs.countP (fun x => decide (y < x))).sum
theorem add_min (s : Nat) (xs ys : List Nat) (h : ∀ a ∈ ys, s ≤ a) : pairs (s::xs) ys = pairs xs ys := by sorry
theorem below_all (s : Nat) (xs : List Nat) (h : ∀ a ∈ xs, s+1 ≤ a) : xs.countP (fun x => decide (s < x)) = xs.length := by sorry
theorem wins_pairs (x y : Face) (w : Word) (s : Nat) : wins x y w = pairs (labels x s w) (labels y s w) := by sorry
end Dice
end
section -- Sharp
namespace Dice
theorem lo_binary {z : Vec} (bz : Box 1 z) : lo z 0 = z.sum := by sorry
theorem lo_binary_one {z : Vec} (bz : Box 1 z) : lo z 1 = 0 := by sorry
theorem binary_lower {x z : Vec} (bx : Box 1 x) (bz : Box 1 z) : lower x z = (x.length - x.sum) * z.sum := by sorry
theorem singleton_middle {a c p q r : Nat} (hp : p ≤ a) (hq : q ≤ c) : Scores a 1 c p q r ↔ (a-p)*(c-q) ≤ r ∧ r + p*q ≤ a*c := by sorry
theorem sharp_family (m : Nat) : Scores (2*m) 1 (2*m) m m (m*m) ∧ ∀ r < m*m, ¬ Scores (2*m) 1 (2*m) m m r := by sorry
end Dice
end
section -- Dice
namespace Dice
theorem two_scores {a k c p q : Nat} (hp : p ≤ a*k) (hq : q ≤ k*c) : ∃ r, Scores a k c p q r := by sorry
theorem best_one_sided {a k c p q r : Nat} (ha : 0 < a) (hc : 0 < c) (avg : a*(k*c-q) ≤ c*p) (quarter : a*c ≤ 4*r) : Scores a k c p q r ↔ r < best a k c p q := by sorry
theorem prefix_threshold {n w : Nat} (hn : 0 < n) (hw : n*n < 2*w) : w ≤ endpoint n ↔ w < best n n n w w := by sorry
theorem table_bound {n : Nat} (h : 1 ≤ n) : (n+1)^3 * (n*n+1)^2 ≤ 32*n^7 := by sorry
theorem recurrences_agree {a b c p q r : Nat} (hq : q ≤ b*c) : r < best a b c p q ↔ slotsDP b a c p (b*c-q) r = true := by sorry
theorem sharp_constant {num den : Nat} (h : 4*num < den) : ∃ m r : Nat, 0 < m ∧ num*((2*m)*(2*m)) ≤ den*r ∧ r ≤ m*m ∧ Scores (2*m) 1 (2*m) m m (m*m) ∧ ¬ Scores (2*m) 1 (2*m) m m r := by sorry
theorem endpoint_dvd {n k S : Nat} (hn : 3 ≤ n) (hk : Golden n k) (e : n*n=k*k+n*k+S) : n ∣ endpoint n ↔ S+2 ≤ k ∨ n=15 := by sorry
theorem fifteen_cap : Golden (15*15) 139 := by sorry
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
theorem small_census : smallPairs =
    [(10,1,10,10,3),(15,0,11,14,8),(15,0,11,15,8),(15,0,14,15,6),
     (15,1,15,15,5),(15,2,15,15,4),(23,0,22,23,9),(23,1,23,23,8),(23,4,23,23,6),
     (36,0,35,36,14),(36,2,35,36,13),(36,1,36,36,13),(44,0,43,44,17),
     (44,1,44,44,16),(44,3,44,44,15),(57,0,56,57,22),(57,1,57,57,21),
     (57,3,57,57,20),(65,1,65,65,24),(70,0,67,70,28),(70,1,68,70,27),
     (70,0,69,70,27),(70,2,69,70,26),(70,1,70,70,26),(70,3,70,70,25),
     (78,0,77,78,30),(78,1,78,78,29)] := by sorry
end Dice
end

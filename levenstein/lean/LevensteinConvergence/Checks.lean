import LevensteinConvergence.Data

/-! # The integer tests for base `e`, decided by the kernel -/

namespace Levenstein
namespace Num

/-- `56/100 · Im p`, rounded down: radius of the inner disk -/
abbrev Rin : ℤ := 804073504

/-- upper bound for `|p|`, in units `2^{-30}` -/
abbrev PU : ℤ := 1475920000

/-- the disk of `e` is contained in the inner disk -/
def inInner (e : Ent) : Bool :=
  decide (0 ≤ Rin - e.ρ) && decide ((e.x - PX) * (e.x - PX) + e.y * e.y ≤ (Rin - e.ρ) * (Rin - e.ρ))

/-- the centre is the point of the circle with half angle tangent `m/160`, `m = 2j+1` -/
def onArc (left : Bool) (m : ℤ) (e : Ent) : Bool :=
  let D := 5 * (160 * 160 + m * m)
  let u := D * (e.x - PX) - (if left then -1 else 1) * (4 * PY * (160 * 160 - m * m))
  let v := D * e.y - 4 * PY * (2 * 160 * m)
  decide (u * u + v * v ≤ (2 * D) * (2 * D)) && decide (e.ρ = 14358660)

/-- value of `AA` so large that `|η| ≤ 1/3` -/
def big (P : Pc) : Bool :=
  let cx := P.lx - l0x
  let cy := P.ly - l0y
  decide (18 * PU * PU ≤ 100 * (cy * PX - cx * PY - 64 * (|cx| + |cy|)
    - (P.ε + 2 * (last P.e P.l).B + ε0) * PU))

def arcOK (left : Bool) (m : ℤ) (P : Pc) : Bool :=
  onArc left m P.e && match P.k with
  | 0 => match P.l with
    | [e'] => down P.e e' && inInner e'
    | _ => false
  | 1 => match P.l with
    | [e'] => up e' P.e && inInner e'
    | _ => false
  | _ => evOK P.e P.l P.lx P.ly P.a P.b P.ε && big P

def curveOK (j : ℤ) (P : Pc) : Bool :=
  let u := 64 * (P.lx - l0x) - (2 * j + 1) * PX
  let v := 64 * (P.ly - l0y) - (2 * j + 1) * PY
  let cap := (if 8 ≤ j ∧ j < 24 then 694949416 else 815560471) - P.e.ρ - 200
  let s := P.ε - ε0 - PU / 64 - 80
  invOK P.e P.l P.lx P.ly P.a P.b P.ε && decide (0 ≤ s) &&
  decide (u * u + v * v ≤ (64 * s) * (64 * s)) && decide (0 ≤ cap) &&
  decide ((P.e.x - PX) * (P.e.x - PX) + P.e.y * P.e.y ≤ cap * cap) &&
  decide (1000 * (PX - P.e.x + P.e.ρ + 200) ≤ 264 * PY) &&
  decide (1000 * (P.e.x - PX + P.e.ρ + 200) ≤ 344 * PY)

def allFrom (t : ℤ → Pc → Bool) : ℤ → List Pc → Bool
  | _, [] => true
  | j, P :: l => t j P && allFrom t (j + 1) l

lemma allFrom_sound {t : ℤ → Pc → Bool} : ∀ (l : List Pc) (j : ℤ), allFrom t j l = true →
    ∀ i : ℕ, i < l.length → ∃ P, t (j + i) P = true := by
  intro l
  induction l with
  | nil => intro j _ i hi; simp at hi
  | cons P l ih =>
    intro j h i hi
    simp only [allFrom, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨P, by simpa using h.1⟩
    | succ i =>
      obtain ⟨P', h'⟩ := ih (j + 1) h.2 i (by simpa using hi)
      exact ⟨P', by rw [← h']; congr 1; push_cast; ring⟩

set_option maxRecDepth 100000 in
lemma arcR_ok : allFrom (fun j => arcOK false (2 * j + 1)) 0 arcR = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma arcL_ok : allFrom (fun j => arcOK true (2 * j + 1)) 0 arcL = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma curve_ok : allFrom curveOK 0 curve = true := by decide +kernel

lemma lenR : arcR.length = 80 := by decide +kernel
lemma lenL : arcL.length = 80 := by decide +kernel
lemma lenC : curve.length = 32 := by decide +kernel

lemma w0_ok : evOK w0e w0l l0x l0y w0a w0b w0ε = true := by decide +kernel
lemma ε0_ok : w0ε + 2 * (last w0e w0l).B ≤ ε0 := by decide +kernel
/-- the starting point: test of the two ends of the interval, `|e^{q} - c|` against `56/100 Im p` -/
lemma q1_ok : expok w0q1.1 w0q1.2.1 w0q1.2.2.1 w0q1.2.2.2 = true := by decide +kernel
lemma q2_ok : expok w0q2.1 w0q2.2.1 w0q2.2.2.1 w0q2.2.2.2 = true := by decide +kernel
lemma q1_lt : (w0q1.2.2.1 - PX) * (w0q1.2.2.1 - PX) + w0q1.2.2.2 * w0q1.2.2.2
    ≤ (Rin - 1000) * (Rin - 1000) := by decide +kernel
lemma q2_gt : (Rin + 1000) * (Rin + 1000)
    ≤ (w0q2.2.2.1 - PX) * (w0q2.2.2.1 - PX) + w0q2.2.2.2 * w0q2.2.2.2 := by decide +kernel
/-- `q` is the point of the inner circle with half angle tangent `k/65536` (left half) -/
def onInner (k x y : ℤ) : Bool :=
  let D := 100 * (65536 * 65536 + k * k)
  let u := D * (x - PX) + 56 * PY * (65536 * 65536 - k * k)
  let v := D * y - 56 * PY * (2 * 65536 * k)
  decide (u * u + v * v ≤ (2 * D) * (2 * D))
lemma q1_on : onInner w0k w0q1.1 w0q1.2.1 = true := by decide +kernel
lemma q2_on : onInner (w0k + 1) w0q2.1 w0q2.2.1 = true := by decide +kernel
lemma w0k_range : 0 < w0k ∧ w0k + 1 < 65536 ∧ w0e.x = w0q1.1 ∧ w0e.y = w0q1.2.1
    ∧ 24700 ≤ w0e.ρ := by decide +kernel

end Num
end Levenstein

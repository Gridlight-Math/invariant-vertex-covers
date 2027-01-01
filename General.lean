module

public import Std

@[expose] public section

/-!
The general lower bounds and equality cases of Theorem 6.
No parity condition, freeness or faithfulness is used.
-/

namespace GeneralMinimum

universe u v
variable {G : Type u} {V : Type v}

open scoped Classical

/-- Finite permutation-action data needed to form S_v from a chosen cover X.
The inverse action is given as a two-sided inverse. -/
structure Action (G : Type u) (V : Type v) where
  elems : List G
  nodup : elems.Nodup
  exhaustive : ∀ h, h ∈ elems
  e : G
  mul : G → G → G
  rightUnit : ∀ h, mul h e = h
  leftPerm : ∀ h, (elems.map (mul h)).Perm elems
  act : G → V → V
  back : G → V → V
  compose : ∀ h x v, act (mul h x) v = act h (act x v)
  leftInv : ∀ h v, back h (act h v) = v
  rightInv : ∀ h v, act h (back h v) = v
  chosen : V → Prop

namespace Action

variable (a : Action G V)

def S (w : V) (x : G) : Prop := a.chosen (a.back x w)

noncomputable def label (w : V) : Nat :=
  (a.elems.filter (fun x => decide (a.S w x))).length

theorem equivariant (h x : G) (w : V) :
    a.S (a.act h w) (a.mul h x) ↔ a.S w x := by
  have eq : a.back (a.mul h x) (a.act h w) = a.back x w := by
    have ee := a.leftInv (a.mul h x) (a.back x w)
    rwa [a.compose, a.rightInv] at ee
  unfold S
  rw [eq]

theorem label_invariant (h : G) (w : V) : a.label (a.act h w) = a.label w := by
  have perm := ((a.leftPerm h).filter (fun x => decide (a.S (a.act h w) x))).length_eq
  rw [List.filter_map, List.length_map] at perm
  simp only [Function.comp_def, a.equivariant] at perm
  exact perm.symm

def Stable (P : List V) : Prop := ∀ h, (P.map (a.act h)).Perm P

noncomputable def layer (P : List V) (j : Nat) : List V :=
  P.filter (fun w => decide (a.label w = j))

theorem layer_stable {P : List V} (stable : a.Stable P) (j : Nat) :
    a.Stable (a.layer P j) := by
  intro h
  have perm := (stable h).filter (fun w => decide (a.label w = j))
  rw [List.filter_map] at perm
  simp only [Function.comp_def, a.label_invariant] at perm
  exact perm

noncomputable def fibre (L : List V) (x : G) : List V :=
  L.filter (fun w => decide (a.S w x))

/-- Every singleton value occurs equally often. More generally this
counts all incidences with x on any invariant vertex list. -/
theorem equal_fibres {L : List V} (stable : a.Stable L) (x : G) :
    (a.fibre L x).length = (a.fibre L a.e).length := by
  have perm := ((stable x).filter (fun w => decide (a.S w x))).length_eq
  rw [List.filter_map, List.length_map] at perm
  have eq : ∀ w, a.S (a.act x w) x ↔ a.S w a.e := by
    intro w
    have h := a.equivariant x a.e w
    rwa [a.rightUnit] at h
  simp only [Function.comp_def, eq] at perm
  exact perm.symm

/-- Conversely a label-one vertex has precisely one singleton value. -/
theorem singleton {P : List V} {w : V} (hw : w ∈ a.layer P 1) :
    ∃ x : G, ∀ y : G, a.S w y ↔ y = x := by
  have h : a.label w = 1 := of_decide_eq_true (List.mem_filter.mp hw).2
  unfold label at h
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h
  refine ⟨x, fun y => ?_⟩
  have m := @List.mem_filter G (fun z => decide (a.S w z)) a.elems y
  rw [hx] at m
  simpa [a.exhaustive] using m.symm

/-- Adding a single vertex increases the sum of all fibre sizes by its label. -/
theorem add_vertex (xs : List G) (L : List V) (w : V) :
    (xs.map (fun x => (a.fibre (w :: L) x).length)).sum =
      (xs.filter (fun x => decide (a.S w x))).length +
      (xs.map (fun x => (a.fibre L x).length)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases hx : a.S w x
    · simp only [fibre, List.filter_cons, hx, decide_true, ite_true, List.length_cons]
      omega
    · simp only [fibre, List.filter_cons, hx, decide_false, Bool.false_eq_true,
        ite_false]
      omega

/-- Each vertex of the first layer contributes exactly one incidence. -/
theorem singleton_sum (L : List V) (one : ∀ w ∈ L, a.label w = 1) :
    (a.elems.map (fun x => (a.fibre L x).length)).sum = L.length := by
  induction L with
  | nil =>
    induction a.elems with
    | nil => simp
    | cons x xs ih => simp [fibre] at ih ⊢; exact ih
  | cons w L ih =>
    rw [a.add_vertex, ih (fun v hv => one v (by simp [hv]))]
    have h := one w (by simp)
    unfold label at h
    rw [h, List.length_cons, Nat.add_comm]

theorem uniform_sum {α : Type u} (xs : List α) (f : α → Nat) (c : Nat)
    (constant : ∀ x ∈ xs, f x = c) : (xs.map f).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, constant x (by simp),
      ih (fun y hy => constant y (by simp [hy])), List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-- A fibre factorization for each part, including its equality case. -/
theorem first_factor {P : List V} (stable : a.Stable P) (x : G) :
    (a.layer P 1).length = a.elems.length * (a.fibre (a.layer P 1) x).length := by
  have st := a.layer_stable stable 1
  rw [← a.singleton_sum (a.layer P 1)
    (fun _ hw => of_decide_eq_true (List.mem_filter.mp hw).2)]
  exact uniform_sum _ _ _ (fun y _ =>
    (a.equal_fibres st y).trans (a.equal_fibres st x).symm)

theorem order_dvd_first {P : List V} (stable : a.Stable P) :
    a.elems.length ∣ (a.layer P 1).length :=
  ⟨_, a.first_factor stable a.e⟩

theorem order_le_first {P : List V} (stable : a.Stable P) (pos : 0 < (a.layer P 1).length) :
    a.elems.length ≤ (a.layer P 1).length :=
  Nat.le_of_dvd pos (a.order_dvd_first stable)

theorem unique_first_fibre {P : List V} (stable : a.Stable P)
    (eq : (a.layer P 1).length = a.elems.length) (x : G) :
    ∃ w : V, a.fibre (a.layer P 1) x = [w] := by
  have pos := List.length_pos_of_mem (a.exhaustive a.e)
  apply List.length_eq_one_iff.mp
  apply Nat.mul_left_cancel pos
  rw [← a.first_factor stable x, eq, Nat.mul_one]

noncomputable def low (P : List V) (s : Nat) : List V :=
  P.filter (fun w => decide (a.label w ≤ s))

noncomputable def high (P : List V) (s : Nat) : List V :=
  P.filter (fun w => decide (s < a.label w))

noncomputable def mass (P : List V) : Nat := (P.map a.label).sum

theorem split_part (P : List V) (s : Nat) :
    P.length = (a.low P s).length + (a.high P s).length ∧
    a.mass P = a.mass (a.low P s) + a.mass (a.high P s) := by
  induction P with
  | nil => simp [low, high, mass]
  | cons w P ih =>
    by_cases h : a.label w ≤ s
    · have h' : ¬ s < a.label w := by omega
      simp only [low, high, mass, List.filter_cons, h, h', decide_true, decide_false,
        Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.sum_cons,
        List.length_cons] at *
      omega
    · have h' : s < a.label w := by omega
      simp only [low, high, mass, List.filter_cons, h, h', decide_true, decide_false,
        Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.sum_cons,
        List.length_cons] at *
      omega

theorem low_step (P : List V) (s : Nat) :
    (a.low P (s+1)).length = (a.low P s).length + (a.layer P (s+1)).length ∧
    a.mass (a.low P (s+1)) = a.mass (a.low P s) + (a.layer P (s+1)).length * (s+1) := by
  induction P with
  | nil => simp [low, layer, mass]
  | cons w P ih =>
    rcases (show a.label w ≤ s ∨ a.label w = s+1 ∨ s+1 < a.label w by omega) with h | h | h
    · have e : a.label w ≠ s+1 := by omega
      have le : a.label w ≤ s+1 := by omega
      simp only [low, layer, mass, List.filter_cons, e, h, le, decide_true, decide_false,
        Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.sum_cons,
        List.length_cons] at *
      omega
    · simp only [low, layer, mass, List.filter_cons, h, Nat.not_succ_le_self, Nat.le_refl,
        decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, List.map_cons,
        List.sum_cons, List.length_cons, Nat.succ_mul] at *
      omega
    · have e : a.label w ≠ s+1 := by omega
      have le : ¬ a.label w ≤ s+1 := by omega
      have lt : ¬ a.label w ≤ s := by omega
      simp only [low, layer, mass, List.filter_cons, e, lt, le, decide_false,
        Bool.false_eq_true, ite_false] at *
      exact ih

theorem low_count (P : List V) (s c : Nat)
    (uniform : ∀ j, 1 ≤ j → j ≤ s → (a.layer P j).length = c) :
    (a.low P s).length = (a.layer P 0).length + c*s ∧
      2*a.mass (a.low P s) = c*s*(s+1) := by
  induction s with
  | zero =>
    have z : a.mass (a.low P 0) = 0 := by
      have allzero : ∀ w ∈ a.low P 0, a.label w = 0 := by
        intro w hw
        exact Nat.eq_zero_of_le_zero (of_decide_eq_true (List.mem_filter.mp hw).2)
      unfold mass
      rw [uniform_sum _ _ _ allzero, Nat.mul_zero]
    rw [z]
    simp [low, layer]
  | succ s ih =>
    obtain ⟨len, wt⟩ := ih (fun j hj le => uniform j hj (by omega))
    obtain ⟨len', wt'⟩ := a.low_step P s
    rw [uniform (s+1) (by omega) (by omega)] at len' wt'
    constructor
    · rw [len', len, Nat.mul_succ]
      omega
    · rw [wt', Nat.mul_add, wt]
      simp only [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      omega

/-- The upper bound s+1 plus layer rigidity determines both part size and mass. -/
theorem part_count (P : List V) (s c : Nat)
    (uniform : ∀ j, 1 ≤ j → j ≤ s → (a.layer P j).length = c)
    (cap : ∀ w ∈ P, a.label w ≤ s+1) :
    P.length = (a.layer P 0).length + c*s + (a.high P s).length ∧
    2*a.mass P = c*s*(s+1) + 2*((a.high P s).length * (s+1)) := by
  have alltop : ∀ w ∈ a.high P s, a.label w = s+1 := by
    intro w hw
    obtain ⟨mem, above⟩ := List.mem_filter.mp hw
    have lt : s < a.label w := of_decide_eq_true above
    have le := cap w mem
    omega
  have wt : a.mass (a.high P s) = (a.high P s).length * (s+1) :=
    uniform_sum _ _ _ alltop
  obtain ⟨len, mass⟩ := a.split_part P s
  obtain ⟨len', mass'⟩ := a.low_count P s c uniform
  rw [len'] at len
  exact ⟨len, by rw [mass, Nat.mul_add, mass', wt]⟩

def vertices (parts : List (List V)) : Nat := (parts.map List.length).sum

noncomputable def zeros (parts : List (List V)) : Nat :=
  (parts.map (fun P => (a.layer P 0).length)).sum

noncomputable def tops (parts : List (List V)) (s : Nat) : Nat :=
  (parts.map (fun P => (a.high P s).length)).sum

noncomputable def weight (parts : List (List V)) : Nat := (parts.map a.mass).sum

theorem total_count (parts : List (List V)) (s c : Nat)
    (uniform : ∀ P ∈ parts, ∀ j, 1 ≤ j → j ≤ s → (a.layer P j).length = c)
    (cap : ∀ P ∈ parts, ∀ w ∈ P, a.label w ≤ s+1) :
    vertices parts = a.zeros parts + parts.length*c*s + a.tops parts s ∧
    2*a.weight parts = parts.length*c*s*(s+1) + 2*(a.tops parts s * (s+1)) := by
  induction parts with
  | nil => simp [vertices, zeros, tops, weight]
  | cons P parts ih =>
    have hd := a.part_count P s c (uniform P (by simp)) (cap P (by simp))
    have tl := ih (fun Q h => uniform Q (by simp [h])) (fun Q h => cap Q (by simp [h]))
    simp only [vertices, zeros, tops, weight, List.map_cons, List.sum_cons, List.length_cons,
      Nat.succ_mul, Nat.add_mul] at *
    omega

end Action

/-- The ceiling and B used throughout. -/
def width (r N : Nat) : Nat := (2*(N-1)+(r-1))/r

def bound (r N s : Nat) : Nat := r*s-N+1

theorem width_bounds {r N s : Nat} (hr : 3 ≤ r) (hn : 2 ≤ N) (hs : s = width r N) :
    1 ≤ s ∧ s < N ∧ 2*(N-1) ≤ r*s ∧ N ≤ r*s ∧ N-1 ≤ bound r N s ∧ s ≤ N-1 := by
  have pos : 0 < r := by omega
  have hi : (2*(N-1)+(r-1))/r ≤ s := Nat.le_of_eq hs.symm
  have lo := (Nat.div_le_iff_le_mul pos).mp hi
  rw [Nat.mul_comm s r] at lo
  have mult := Nat.mul_le_mul_left (N-1) (show 2 ≤ r by omega)
  rw [Nat.mul_comm (N-1) 2] at mult
  have upper : s ≤ N-1 := by
    rw [hs, width, Nat.div_le_iff_le_mul pos]
    omega
  have lower : 1 ≤ s := by
    rw [hs, width, Nat.le_div_iff_mul_le pos, Nat.one_mul]
    omega
  unfold bound
  omega

/-- The top contribution t is possible only in the divisible case.
Cross-multiplied exact rounding then gives the integer equality b=cB+t. -/
theorem exact_optimum {r N s c W b t : Nat}
    (hr : 3 ≤ r) (hn : 2 ≤ N) (hs : s = width r N)
    (extra : t = 0 ∨ r*s = 2*(N-1))
    (mass : 2*W = r*c*s*(s+1) + 2*(t*(s+1)))
    (exact : b*(r*s*(s+1)) = bound r N s*(2*W)) :
    b = c * bound r N s + t := by
  obtain ⟨sp, _, _, _, _, _⟩ := width_bounds hr hn hs
  have pos := Nat.mul_pos (Nat.mul_pos (show 0 < r by omega) sp)
    (show 0 < s+1 by omega)
  have top : bound r N s * (2 * (t * (s+1))) = t * (r*s*(s+1)) := by
    rcases extra with zero | eq
    · simp [zero]
    · have twice : bound r N s * 2 = r*s := by unfold bound; omega
      rw [← Nat.mul_assoc, twice]
      ac_rfl
  apply Nat.mul_right_cancel pos
  rw [exact, mass, Nat.mul_add, top, Nat.add_mul]
  congr 1
  ac_rfl

def ceilingCap (r N : Nat) : Nat := 1 + 2*(N-1)/r

theorem cap_bounds {r N s : Nat} (hr : 3 ≤ r) (hn : 2 ≤ N) (hs : s = width r N) :
    ceilingCap r N ≤ s+1 ∧ (ceilingCap r N ≤ s ∨ r*s = 2*(N-1)) := by
  have rs := (width_bounds hr hn hs).2.2.1
  have le : 2*(N-1)/r ≤ s := by
    rw [Nat.div_le_iff_le_mul (by omega), Nat.mul_comm s r]
    omega
  unfold ceilingCap
  constructor
  · omega
  · by_cases high : s ≤ 2*(N-1)/r
    · have lower := (Nat.le_div_iff_mul_le (show 0 < r by omega)).mp high
      rw [Nat.mul_comm s r] at lower
      exact Or.inr (by omega)
    · exact Or.inl (by omega)

namespace Action

variable (a : Action G V)

theorem unit_act (w : V) : a.act a.e w = w := by
  have eq := a.compose a.e a.e w
  rw [a.rightUnit] at eq
  have ee := congrArg (a.back a.e) eq
  simp only [a.leftInv] at ee
  exact ee.symm

theorem unit_back (w : V) : a.back a.e w = w := by
  have eq := a.leftInv a.e w
  rwa [a.unit_act] at eq

noncomputable def picked (P : List V) : Nat :=
  (P.filter (fun w => decide (a.chosen w))).length

noncomputable def ordinary (parts : List (List V)) : Nat :=
  (parts.map a.picked).sum

theorem mass_picked {P : List V} (stable : a.Stable P) :
    a.mass P = a.elems.length * a.picked P := by
  have incidences : a.mass P =
      (a.elems.map (fun x => (a.fibre P x).length)).sum := by
    clear stable
    induction P with
    | nil =>
      induction a.elems with
      | nil => simp [mass]
      | cons x xs ih => simp [mass, fibre] at ih ⊢; exact ih
    | cons w P ih =>
      rw [a.add_vertex, ← ih]
      rfl
  have identity : (a.fibre P a.e).length = a.picked P := by
    simp only [fibre, picked, S, a.unit_back]
  rw [incidences]
  exact uniform_sum _ _ _ (fun x _ => (a.equal_fibres stable x).trans identity)

theorem weight_ordinary (parts : List (List V)) (stable : ∀ P ∈ parts, a.Stable P) :
    a.weight parts = a.elems.length * a.ordinary parts := by
  induction parts with
  | nil => simp [weight, ordinary]
  | cons P parts ih =>
    have head := a.mass_picked (stable P (by simp))
    have tail := ih (fun Q h => stable Q (by simp [h]))
    simp only [weight, ordinary, List.map_cons, List.sum_cons, Nat.mul_add, head] at *
    rw [tail]

theorem no_extra {parts : List (List V)} {s : Nat}
    (cap : ∀ P ∈ parts, ∀ w ∈ P, a.label w ≤ s) : a.tops parts s = 0 := by
  have all : ∀ P ∈ parts, (a.high P s).length = 0 := by
    intro P hp
    have empty : a.high P s = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro w hw h
      have lt : s < a.label w := of_decide_eq_true h
      exact Nat.not_lt_of_le (cap P hp w hw) lt
    rw [empty, List.length_nil]
  unfold tops
  rw [uniform_sum _ _ _ all, Nat.mul_zero]

def Hits (edges : List V → Prop) (C : List V) : Prop :=
  ∀ e, edges e → ∃ w ∈ e, w ∈ C

def Full (edges : List V → Prop) (parts : List (List V)) : Prop :=
  ∀ e, edges e → ∀ P ∈ parts, ∃ w ∈ e, w ∈ P

/-- The ordinary set is chosen by the field 'chosen'.
The rounding cap and the common positive layer counts are upstream
hypotheses. The ratio is cross-multiplied to avoid all division. -/
structure Profile (parts : List (List V)) (r N s c b : Nat) where
  order : a.elems.length = N
  arity : parts.length = r
  hr : 3 ≤ r
  hn : 2 ≤ N
  hs : s = width r N
  positive : 0 < c
  stable : ∀ P ∈ parts, a.Stable P
  uniform : ∀ P ∈ parts, ∀ j, 1 ≤ j → j ≤ s → (a.layer P j).length = c
  cap : ∀ P ∈ parts, ∀ w ∈ P, a.label w ≤ ceilingCap r N
  ratio : b*(r*s*(s+1)) = 2*N*bound r N s*a.ordinary parts
  edges : List V → Prop
  optimal : ∀ C, a.Stable C → Hits edges C → b ≤ C.length

variable {a : Action G V} {parts : List (List V)} {r N s c b : Nat}

namespace Profile

variable (p : a.Profile parts r N s c b)

include p

theorem order_dvd : N ∣ c := by
  have pos := p.hr
  have ar := p.arity
  obtain ⟨P, mem⟩ := List.exists_mem_of_length_pos
    (show 0 < parts.length by omega)
  have dvd := a.order_dvd_first (p.stable P mem)
  have one := (width_bounds p.hr p.hn p.hs).1
  rwa [p.order, p.uniform P mem 1 (by omega) one] at dvd

theorem order_le : N ≤ c := Nat.le_of_dvd p.positive p.order_dvd

theorem counts :
    vertices parts = a.zeros parts + r*c*s + a.tops parts s ∧
    2*a.weight parts = r*c*s*(s+1) + 2*(a.tops parts s * (s+1)) := by
  have upper := (cap_bounds p.hr p.hn p.hs).1
  have cnt := a.total_count parts s c p.uniform
    (fun P hp w hw => Nat.le_trans (p.cap P hp w hw) upper)
  rwa [p.arity] at cnt

theorem optimum : b = c*bound r N s + a.tops parts s := by
  have high : a.tops parts s = 0 ∨ r*s = 2*(N-1) := by
    rcases (cap_bounds p.hr p.hn p.hs).2 with small | eq
    · exact Or.inl (a.no_extra (fun P hp w hw => Nat.le_trans (p.cap P hp w hw) small))
    · exact Or.inr eq
  apply exact_optimum p.hr p.hn p.hs high p.counts.2
  rw [p.ratio, a.weight_ordinary parts p.stable, p.order]
  ac_rfl

theorem part_size {P : List V} (mem : P ∈ parts) :
    P.length = (a.layer P 0).length + c*s + (a.high P s).length := by
  have upper := (cap_bounds p.hr p.hn p.hs).1
  exact (a.part_count P s c (p.uniform P mem)
    (fun w hw => Nat.le_trans (p.cap P mem w hw) upper)).1

omit p in
theorem count_lower {m : Nat} (lower : ∀ P ∈ parts, m ≤ P.length) :
    parts.length*m ≤ vertices parts ∧
    (vertices parts = parts.length*m ↔ ∀ P ∈ parts, P.length = m) := by
  induction parts with
  | nil => simp [vertices]
  | cons P parts ih =>
    have head := lower P (by simp)
    obtain ⟨min, atMin⟩ := ih (fun Q h => lower Q (by simp [h]))
    have size : vertices (P :: parts) = P.length + vertices parts := by simp [vertices]
    rw [size, List.length_cons, Nat.succ_mul]
    refine ⟨by omega, ?_⟩
    constructor
    · intro eq Q mem
      rcases List.mem_cons.mp mem with rfl | tail
      · omega
      · exact atMin.mp (by omega) Q tail
    · intro every
      have tail := atMin.mpr (fun Q h => every Q (by simp [h]))
      have h := every P (by simp)
      omega

theorem partial_lower : r*N*s ≤ vertices parts := by
  have mono := Nat.mul_le_mul_right s (Nat.mul_le_mul_left r p.order_le)
  have size := p.counts.1
  omega

theorem partial_equality :
    vertices parts = r*N*s ↔ c = N ∧ ∀ P ∈ parts,
      a.layer P 0 = [] ∧ a.high P s = [] ∧ P.length = N*s := by
  have sp := (width_bounds p.hr p.hn p.hs).1
  have rp : 0 < r := Nat.lt_of_lt_of_le (by decide) p.hr
  have per : ∀ P ∈ parts, c*s ≤ P.length := by
    intro P h
    have := p.part_size h
    omega
  obtain ⟨min, atMin⟩ := count_lower per
  rw [p.arity, ← Nat.mul_assoc] at min atMin
  constructor
  · intro eq
    have mono := Nat.mul_le_mul_right s (Nat.mul_le_mul_left r p.order_le)
    have cn : c = N := Nat.mul_left_cancel rp (Nat.mul_right_cancel sp
      (show r*c*s = r*N*s by omega))
    refine ⟨cn, ?_⟩
    intro P h
    have len := atMin.mp (by omega) P h
    have size := p.part_size h
    rw [cn] at len size
    exact ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega), len⟩
  · rintro ⟨cn, all⟩
    rw [← cn]
    apply atMin.mpr
    intro P h
    rw [cn]
    exact (all P h).2.2

theorem part_cover (full : Full p.edges parts) :
    ∀ P ∈ parts, b ≤ P.length := by
  intro P hp
  exact p.optimal P (p.stable P hp) (fun e he => full e he P hp)

theorem full_middle (full : Full p.edges parts) :
    r*b ≤ vertices parts ∧ (vertices parts = r*b ↔ ∀ P ∈ parts, P.length = b) := by
  have per := count_lower (p.part_cover full)
  rwa [p.arity] at per

theorem full_lower (full : Full p.edges parts) : r*N*bound r N s ≤ vertices parts := by
  have mono := Nat.mul_le_mul_right (bound r N s) p.order_le
  have min : N*bound r N s ≤ b := by have := p.optimum; omega
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left r min) (p.full_middle full).1

omit p in
theorem vanishing_summands {α : Type u} {xs : List α} {f : α → Nat}
    (zero : (xs.map f).sum = 0) : ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons] at zero
    intro y mem
    rcases List.mem_cons.mp mem with rfl | tail
    · omega
    · exact ih (by omega) y tail

theorem full_equality (full : Full p.edges parts) :
    vertices parts = r*N*bound r N s ↔
      c = N ∧ b = N*bound r N s ∧ a.tops parts s = 0 ∧
      ∀ P ∈ parts, a.high P s = [] ∧ P.length = b ∧
        (a.layer P 0).length = N*(bound r N s - s) := by
  obtain ⟨_, _, _, _, lb, sb⟩ := width_bounds p.hr p.hn p.hs
  have hn := p.hn
  have rp : 0 < r := Nat.lt_of_lt_of_le (by decide) p.hr
  have bp : 0 < bound r N s := by omega
  obtain ⟨rmin, atMin⟩ := p.full_middle full
  constructor
  · intro eq
    rw [Nat.mul_assoc] at eq
    have mono := Nat.mul_le_mul_right (bound r N s) p.order_le
    have opt := p.optimum
    have min : N*bound r N s ≤ b := by omega
    have rmono := Nat.mul_le_mul_left r min
    have tight : b = N*bound r N s := Nat.mul_left_cancel rp
      (show r*b = r*(N*bound r N s) by omega)
    have cn : c = N := Nat.mul_right_cancel bp
      (show c*bound r N s = N*bound r N s by omega)
    have extra : a.tops parts s = 0 := by omega
    refine ⟨cn, tight, extra, ?_⟩
    intro P h
    have noTop : (a.high P s).length = 0 := vanishing_summands extra P h
    have len := atMin.mp (by omega) P h
    have size := p.part_size h
    rw [cn] at size
    refine ⟨List.length_eq_zero_iff.mp noTop, len, ?_⟩
    rw [Nat.mul_sub]
    omega
  · rintro ⟨_, tight, _, all⟩
    have eq := atMin.mpr (fun P h => (all P h).2.1)
    rw [eq, tight, Nat.mul_assoc]

/-- At either minimum, every group value labels a unique first-layer vertex
in each part, irrespective of faithfulness on the other layers. -/
theorem bijective_first_at_minimum
    (minimal : vertices parts = r*N*s ∨
      (Full p.edges parts ∧ vertices parts = r*N*bound r N s)) :
    ∀ P ∈ parts, ∀ x : G, ∃ w : V, a.fibre (a.layer P 1) x = [w] := by
  have cn : c = N := by
    rcases minimal with eq | ⟨full, eq⟩
    · exact (p.partial_equality.mp eq).1
    · exact ((p.full_equality full).mp eq).1
  intro P h x
  apply a.unique_first_fibre (p.stable P h) _ x
  rw [p.uniform P h 1 (by omega) (width_bounds p.hr p.hn p.hs).1, cn, p.order]

/-- In fact, the whole first layer is parametrized bijectively by h ↦ h•u,
where u is the unique point carrying the identity. -/
theorem regular_first_at_minimum
    (minimal : vertices parts = r*N*s ∨
      (Full p.edges parts ∧ vertices parts = r*N*bound r N s))
    {P : List V} (mem : P ∈ parts) :
    ∃ u ∈ a.layer P 1, a.S u a.e ∧
      (∀ h, a.act h u ∈ a.layer P 1) ∧ Function.Injective (fun h => a.act h u) ∧
      ∀ w ∈ a.layer P 1, ∃ h, a.act h u = w := by
  have unique := p.bijective_first_at_minimum minimal P mem
  obtain ⟨u, ue⟩ := unique a.e
  have mu : u ∈ a.fibre (a.layer P 1) a.e := by rw [ue]; simp
  have lu := (List.mem_filter.mp mu).1
  have su : a.S u a.e := of_decide_eq_true (List.mem_filter.mp mu).2
  have tr : ∀ h, a.act h u ∈ a.layer P 1 := by
    intro h
    apply ((a.layer_stable (p.stable P mem) 1 h).mem_iff).mp
    exact List.mem_map.mpr ⟨u, lu, rfl⟩
  have image : ∀ h, a.S (a.act h u) h := by
    intro h
    have eq := (a.equivariant h a.e u).mpr su
    rwa [a.rightUnit] at eq
  refine ⟨u, lu, su, tr, ?_, ?_⟩
  · intro h k eq
    obtain ⟨x, one⟩ := a.singleton (tr k)
    have val := image h
    change a.act h u = a.act k u at eq
    rw [eq] at val
    exact ((one h).mp val).trans ((one k).mp (image k)).symm
  · intro w hw
    obtain ⟨x, one⟩ := a.singleton hw
    obtain ⟨y, fibre⟩ := unique x
    have first : w ∈ a.fibre (a.layer P 1) x :=
      List.mem_filter.mpr ⟨hw, decide_eq_true ((one x).mpr rfl)⟩
    have second : a.act x u ∈ a.fibre (a.layer P 1) x :=
      List.mem_filter.mpr ⟨tr x, decide_eq_true (image x)⟩
    rw [fibre, List.mem_singleton] at first second
    exact ⟨x, second.trans first.symm⟩

end Profile
end Action
end GeneralMinimum

open GeneralMinimum GeneralMinimum.Action GeneralMinimum.Action.Profile

end

module

public import Cycle
public import General

@[expose] public section

/-!
Sharpness, manuscript lines 147–154. Both constructions are represented
explicitly. The only external inequality used in the final equality
argument is the ordinary rounding bound for the constructed base graph.
-/

namespace Sharp

open CyclicLift
open GeneralMinimum (width bound width_bounds)
open scoped Classical

variable {r N s B w : Nat} {full : Bool}

/-- Slot j has label s-j, with natural subtraction. Thus slots 0 through
s-1 carry the positive labels in descending order. Later slots carry 0. -/
abbrev Cell (r w : Nat) := Fin r × Fin w

def label (s : Nat) (p : Cell r w) := s - p.2.val

def W₀ (r s : Nat) := r*s*(s+1)/2

def slots (full : Bool) (s B : Nat) : Nat := if full then B else s

/-- The parameters of both bases. No cap, extremality or cover bounds
are part of the data. -/
structure Params (r N s B w : Nat) (full : Bool) : Prop where
  arity : 3 ≤ r
  order : 2 ≤ N
  width_eq : s = width r N
  bound_eq : B = bound r N s
  slots_eq : w = slots full s B

namespace Params

variable (p : Params r N s B w full)
include p

theorem facts : 1 ≤ s ∧ s ≤ w ∧ N ≤ r*s ∧ 1 ≤ B ∧ B = r*s-N+1 := by
  obtain ⟨pos, _, _, enough, bl, sl⟩ := width_bounds p.arity p.order p.width_eq
  rw [← p.bound_eq] at bl
  have size : s ≤ w := by
    rw [p.slots_eq, slots]
    split <;> omega
  exact ⟨pos, size, enough, by omega, p.bound_eq⟩

theorem slots_pos : 0 < w := by
  obtain ⟨sp, sw, _⟩ := p.facts
  omega

theorem full_slots (h : full = true) : w = B := by simp [p.slots_eq, slots, h]

end Params

/-- Choose one slot in the head part or, when allowed, omit that part. -/
def rows (full : Bool) (w : Nat) : List (Fin r) → List (List (Cell r w))
  | [] => [[]]
  | i :: is =>
    let rest := rows full w is
    (List.finRange w).flatMap (fun j => rest.map (fun e => (i,j) :: e)) ++
      if full then [] else rest

theorem mem_cons_rows {i : Fin r} {is : List (Fin r)} {e : List (Cell r w)} :
    e ∈ rows full w (i :: is) ↔
      (∃ j : Fin w, ∃ d ∈ rows full w is, (i,j) :: d = e) ∨
      (full = false ∧ e ∈ rows full w is) := by
  cases full <;> simp [rows, List.mem_flatMap, List.mem_map]

/-- All partial transversals occur in the canonical order of parts. -/
theorem partial_rows (is : List (Fin r)) (e : List (Cell r w)) :
    e ∈ rows false w is ↔ (e.map Prod.fst).Sublist is := by
  induction is generalizing e with
  | nil => simp [rows]
  | cons i is ih =>
    rw [mem_cons_rows, List.sublist_cons_iff]
    constructor
    · rintro (⟨j,d,hd,rfl⟩ | ⟨_,mem⟩)
      · exact Or.inr ⟨_, rfl, (ih d).mp hd⟩
      · exact Or.inl ((ih e).mp mem)
    · rintro (sub | ⟨tail, eq, sub⟩)
      · exact Or.inr ⟨rfl, (ih e).mpr sub⟩
      · cases e with
        | nil => simp at eq
        | cons p d =>
          obtain ⟨u,j⟩ := p
          simp only [List.map_cons, List.cons.injEq] at eq
          obtain ⟨rfl, rfl⟩ := eq
          exact Or.inl ⟨j,d,(ih d).mpr sub,rfl⟩

/-- Exactly the full transversals occur in the uniform base. -/
theorem full_rows (is : List (Fin r)) (e : List (Cell r w)) :
    e ∈ rows true w is ↔ e.map Prod.fst = is := by
  induction is generalizing e with
  | nil => simp [rows]
  | cons i is ih =>
    rw [mem_cons_rows]
    constructor
    · rintro (⟨j,d,hd,rfl⟩ | ⟨h,_⟩)
      · rw [List.map_cons, (ih d).mp hd]
      · cases h
    · intro eq
      cases e with
      | nil => simp at eq
      | cons p d =>
        obtain ⟨u,j⟩ := p
        simp only [List.map_cons, List.cons.injEq] at eq
        obtain ⟨rfl,h⟩ := eq
        exact Or.inl ⟨j,d,(ih d).mpr h,rfl⟩

theorem unique_parts {e : List (Cell r w)}
    (mem : e ∈ rows full w (List.finRange r)) : (e.map Prod.fst).Nodup := by
  cases full with
  | false => exact List.Nodup.sublist ((partial_rows _ _).mp mem) (all_nodup r)
  | true => rw [(full_rows _ _).mp mem]; exact all_nodup r

theorem complete_row {is : List (Fin r)} {e : List (Cell r w)}
    (eq : e.map Prod.fst = is) : e ∈ rows full w is := by
  cases full
  · exact (partial_rows _ _).mpr (by rw [eq]; exact List.Sublist.refl _)
  · exact (full_rows _ _).mpr eq

def gridEdges (r w s N : Nat) (full : Bool) : List (List (Cell r w)) :=
  (rows full w (List.finRange r)).filter (fun e => decide (N ≤ total e (label s)))

theorem mem_edges {e : List (Cell r w)} :
    e ∈ gridEdges r w s N full ↔
      e ∈ rows full w (List.finRange r) ∧ N ≤ total e (label s) := by
  simp [gridEdges]

theorem top_edge (p : Params r N s B w full) :
    ∃ e, e ∈ gridEdges r w s N full := by
  let j : Fin w := ⟨0, p.slots_pos⟩
  let top : Fin r → Cell r w := fun i => (i,j)
  refine ⟨(List.finRange r).map top, mem_edges.mpr ⟨complete_row ?_, ?_⟩⟩
  · simp [top, Function.comp_def]
  · have eq : total ((List.finRange r).map top) (label s) = r*s := by
      unfold total
      rw [List.map_map]
      change total (List.finRange r) (fun _ => s) = r*s
      rw [total_const, List.length_finRange]
    rw [eq]
    exact p.facts.2.2.1

def base (p : Params r N s B w full) : Hypergraph (Cell r w) where
  vertices := (List.finRange r).flatMap (fibreList w)
  nodup := fibre_nodup w (all_nodup r)
  complete := by
    rintro ⟨i,j⟩
    exact List.mem_flatMap.mpr ⟨i, all_mem _, List.mem_map.mpr ⟨j, all_mem _, rfl⟩⟩
  edges := gridEdges r w s N full
  existsEdge := top_edge p
  distinct := by
    intro e mem
    exact nodup_preimage (unique_parts (mem_edges.mp mem).1)
  inhabited := by
    intro e mem empty
    have h := (mem_edges.mp mem).2
    have n := p.order
    rw [empty] at h
    simp [total] at h
    omega

theorem partite (p : Params r N s B w full) : Partite (base p) Prod.fst :=
  fun _ mem => unique_parts (mem_edges.mp mem).1

theorem uniform (p : Params r N s B w full) (h : full = true) : Uniform (base p) r := by
  subst full
  intro e mem
  have eq := (full_rows _ _).mp (mem_edges.mp mem).1
  have len := congrArg List.length eq
  rwa [List.length_map, List.length_finRange] at len

theorem base_size (p : Params r N s B w full) : (base p).vertices.length = r*w := by
  change ((List.finRange r).flatMap (fibreList w)).length = _
  rw [List.length_flatMap]
  have eq : (fun i : Fin r => (fibreList w i).length) = fun _ => w := by
    funext i; simp [fibreList]
  rw [eq]
  exact (total_const (List.finRange r) w).trans (by rw [List.length_finRange])

/-- The positive entries are s,s-1,...,1. Extra columns contribute zero. -/
theorem row_mass (w s : Nat) (sw : s ≤ w) :
    2 * total (List.finRange w) (fun j => s-j.val) = s*(s+1) := by
  induction w generalizing s with
  | zero =>
    have eq : s = 0 := by omega
    simp [eq, total]
  | succ w ih =>
    cases s with
    | zero => simp [total_const]
    | succ s =>
      have h := ih s (by omega)
      simp only [List.finRange_succ, total, List.map_cons, List.map_map, Function.comp_def,
        List.sum_cons, Fin.val_succ, Fin.val_zero, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      unfold total at h
      rw [Nat.mul_add, h]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

theorem total_mass (p : Params r N s B w full) :
    2 * total (base p).vertices (label s) = r*s*(s+1) := by
  change 2 * total ((List.finRange r).flatMap (fibreList w)) (label s) = _
  rw [total_flat, ← total_scale]
  have per : ∀ i : Fin r, 2 * total (fibreList w i) (label s) = s*(s+1) := by
    intro i
    unfold fibreList total
    rw [List.map_map]
    exact row_mass w s p.facts.2.1
  rw [total_congr (g := fun _ => s*(s+1)) (fun i _ => per i), total_const,
    List.length_finRange, Nat.mul_assoc]

theorem weight_W₀ (p : Params r N s B w full) :
    total (base p).vertices (label s) = W₀ r s := by
  unfold W₀
  rw [← total_mass p, Nat.mul_div_cancel_left _ (by decide)]

theorem twice_W₀ (p : Params r N s B w full) : 2 * W₀ r s = r*s*(s+1) := by
  rw [← weight_W₀ p, total_mass p]

theorem feasible (p : Params r N s B w full) : Feasible (base p) N (label s) :=
  fun _ mem => (mem_edges.mp mem).2

theorem weighted_upper (p : Params r N s B w full) : tauN (base p) N ≤ W₀ r s := by
  rw [← weight_W₀ p]
  exact (tauN_spec (base p) N).2 _ (feasible p)

/-- If a row has c selected entries and c < w, the first c+1 slots
contain a missed entry. This quantitative substitute for a largest
missed label also handles rows containing zero labels. -/
theorem missed_slot (C : Cell r w → Prop) (i : Fin r) (lt : copies C i < w) :
    ∃ j : Fin w, j.val ≤ copies C i ∧ ¬ C (i,j) := by
  apply Classical.byContradiction
  intro none
  have mono : ∀ j ∈ List.finRange w,
      bit (j.val < copies C i + 1) ≤ bit (C (i,j)) := by
    intro j _
    by_cases small : j.val < copies C i + 1
    · have hit : C (i,j) :=
        Classical.byContradiction (fun nh => none ⟨j, by omega, nh⟩)
      simp [bit, small, hit]
    · simp [bit, small]
  have bound : total (List.finRange w) (fun j => bit (j.val < copies C i + 1))
        ≤ copies C i := total_mono mono
  rw [prefix_size, Nat.min_eq_left (by omega)] at bound
  omega

theorem cost_rows (p : Params r N s B w full) (C : Cell r w → Prop) :
    cost (base p) C = total (List.finRange r) (copies C) := by
  change total ((List.finRange r).flatMap (fibreList w)) (fun x => bit (C x)) = _
  rw [total_flat]
  apply total_congr
  intro i _
  simp only [total, fibreList, List.map_map, Function.comp_def, copies]

/-- Assemble one missed transversal whose label sum plus the selected
cost is at least the total of the per-part maxima. In full mode the
strict cost condition guarantees no part was selected in its entirety. -/
theorem missed_row (s : Nat) (sw : s ≤ w) (C : Cell r w → Prop)
    (is : List (Fin r)) (small : full = true → total is (copies C) < w) :
    ∃ e ∈ rows full w is, (∀ p ∈ e, ¬ C p) ∧
      is.length * s ≤ total is (copies C) + total e (label s) := by
  induction is with
  | nil => exact ⟨[], by simp [rows], by simp, by simp⟩
  | cons i is ih =>
    have split : total (i :: is) (copies C) = copies C i + total is (copies C) := rfl
    rw [split] at small
    obtain ⟨e, mem, miss, enough⟩ := ih (fun h => by have := small h; omega)
    by_cases lt : copies C i < w
    · obtain ⟨j, le, nh⟩ := missed_slot C i lt
      refine ⟨(i,j) :: e, mem_cons_rows.mpr (Or.inl ⟨j,e,mem,rfl⟩), ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | tail
        · exact nh
        · exact miss x tail
      · have head : s ≤ copies C i + (s - j.val) := by omega
        have weight : total ((i,j) :: e) (label s) =
            s - j.val + total e (label s) := rfl
        rw [split, weight, List.length_cons, Nat.succ_mul]
        omega
    · have partialOnly : full = false := by
        cases full with
        | false => rfl
        | true => have := small rfl; omega
      exact ⟨e, mem_cons_rows.mpr (Or.inr ⟨partialOnly, mem⟩), miss,
        by rw [split, List.length_cons, Nat.succ_mul]; omega⟩

theorem cover_lower (p : Params r N s B w full) {C : Cell r w → Prop}
    (cover : Cover (base p) C) : B ≤ cost (base p) C := by
  apply Nat.le_of_not_lt
  intro cheap
  rw [cost_rows] at cheap
  obtain ⟨_, sw, enough, _, boundEq⟩ := p.facts
  have small : full = true → total (List.finRange r) (copies C) < w := by
    intro h; have := p.full_slots h; omega
  obtain ⟨e, mem, miss, wt⟩ := missed_row s sw C (List.finRange r) small
  rw [List.length_finRange] at wt
  have he : e ∈ (base p).edges := mem_edges.mpr ⟨mem, by omega⟩
  obtain ⟨x, hx, cx⟩ := cover e he
  exact miss x hx cx

theorem ordinary_lower (p : Params r N s B w full) : B ≤ tau (base p) := by
  obtain ⟨C, cover, eq⟩ := (tau_spec (base p)).1
  rw [← eq]
  exact cover_lower p cover

/-- Exact cross-multiplication of τ ≤ p τ_N, with p=2B/(rs(s+1)).
It is only required for the chosen base. -/
def Rounding (F : Hypergraph (Cell r w)) (N s B : Nat) : Prop :=
  tau F * (r*s*(s+1)) ≤ 2*B*tauN F N

theorem positive_mass (p : Params r N s B w full) : 0 < W₀ r s := by
  have rp := p.arity
  have sp := p.facts.1
  have pos := Nat.mul_pos (Nat.mul_pos (show 0 < r by omega) sp) (show 0 < s+1 by omega)
  have eq := twice_W₀ p
  omega

theorem equality (p : Params r N s B w full) (rounding : Rounding (base p) N s B) :
    tau (base p) = B ∧ tauN (base p) N = W₀ r s := by
  have lo := ordinary_lower p
  have hi := weighted_upper p
  have bp := p.facts.2.2.2.1
  unfold Rounding at rounding
  rw [← twice_W₀ p, Nat.mul_left_comm (tau (base p)) 2, Nat.mul_assoc 2 B] at rounding
  have mid := Nat.le_of_mul_le_mul_left rounding (show 0 < 2 by decide)
  have left := Nat.mul_le_mul_right (W₀ r s) lo
  have right := Nat.mul_le_mul_left B hi
  exact ⟨Nat.le_antisymm (Nat.le_of_mul_le_mul_right (Nat.le_trans mid right)
      (positive_mass p)) lo,
    Nat.le_antisymm hi (Nat.le_of_mul_le_mul_left (Nat.le_trans left mid) bp)⟩

/-- Any exhaustive enumeration of the product has the required size.
This lets us use cycle's existential conclusion without selecting a
particular implementation of its vertex enumeration. -/
theorem product_size {V : Type} (F : Hypergraph V) (L : Hypergraph (V × Fin N)) :
    L.vertices.length = F.vertices.length * N := by
  have perm : L.vertices.Perm (F.vertices.flatMap (fibreList N)) := by
    apply nodup_perm L.nodup (fibre_nodup N F.nodup)
    rintro ⟨v,t⟩
    exact ⟨fun _ => List.mem_flatMap.mpr ⟨v, F.complete v,
      List.mem_map.mpr ⟨t, all_mem _, rfl⟩⟩, fun _ => L.complete _⟩
  rw [perm.length_eq, List.length_flatMap]
  have eq : (fun v : V => (fibreList N v).length) = fun _ => N := by
    funext v; simp [fibreList]
  rw [eq]
  exact total_const F.vertices N

/-- Package the unconditional base statements without a rounding hypothesis. -/
structure BaseBounds (F : Hypergraph (Cell r w)) (N s B : Nat) (full : Bool) : Prop where
  partite : Partite F Prod.fst
  uniform : full = true → Uniform F r
  size : F.vertices.length = r*w
  labels : Feasible F N (label s)
  weight : total F.vertices (label s) = W₀ r s
  lower : B ≤ tau F
  upper : tauN F N ≤ W₀ r s

theorem bounds (p : Params r N s B w full) : BaseBounds (base p) N s B full :=
  ⟨partite p, uniform p, base_size p, feasible p, weight_W₀ p,
    ordinary_lower p, weighted_upper p⟩

/-- Both kinds of size and the two minima after cyclic lifting.
The last identity gives the sharp ratio without dividing natural numbers. -/
structure LiftBounds (F : Hypergraph (Cell r w)) (L : Hypergraph (Cell r w × Fin N))
    (s B : Nat) (full : Bool) [NeZero N] : Prop where
  action : FreeCyclic L
  partite : Partite L (fun p => p.1.1)
  preserves : ∀ g : Fin N, ∀ p : Cell r w × Fin N, (rotate g p).1.1 = p.1.1
  uniform : full = true → Uniform L r
  size : L.vertices.length = r*N*w
  ordinary : tau L = tauN F N
  invariant : tauFixed L = N*tau F
  ordinary_le : tau L ≤ W₀ r s
  invariant_ge : N*B ≤ tauFixed L
  sharp : Rounding F N s B →
    tau F = B ∧ tauN F N = W₀ r s ∧ tau L = W₀ r s ∧ tauFixed L = N*B ∧
    0 < tau L ∧ tauFixed L * (r*s*(s+1)) = 2*N*B*tau L

/-- Apply the preceding cyclic lifting theorem, including its freeness
and part-structure conclusions. No rounding input is needed to form L. -/
theorem lifted [NeZero N] (p : Params r N s B w full) :
    ∃ L : Hypergraph (Cell r w × Fin N), LiftBounds (base p) L s B full := by
  obtain ⟨L, free, ord, inv, unif, parts⟩ := CyclicLift.cycle (N := N) (base p)
  obtain ⟨part, preserves⟩ := parts (Fin r) Prod.fst (partite p)
  refine ⟨L, free, part, preserves, fun h => unif _ (uniform p h), ?_, ord, inv,
    ?_, ?_, ?_⟩
  · rw [product_size (base p) L, base_size p]
    ac_rfl
  · rw [ord]
    exact weighted_upper p
  · rw [inv]
    exact Nat.mul_le_mul_left N (ordinary_lower p)
  · intro rounding
    obtain ⟨eq, eqN⟩ := equality p rounding
    rw [ord, inv, eq, eqN]
    refine ⟨rfl, rfl, rfl, rfl, positive_mass p, ?_⟩
    rw [← twice_W₀ p]
    ac_rfl

/-- Every r ≥ 3, N ≥ 2 and either convention. In partial mode the base
and lift have rs and rNs vertices. In full mode they have rB and rNB. -/
theorem all_parameters (r N : Nat) (hr : 3 ≤ r) (hn : 2 ≤ N) (full : Bool) :
    let s := width r N
    let B := bound r N s
    let w := slots full s B
    letI : NeZero N := ⟨by omega⟩
    ∃ F : Hypergraph (Cell r w), BaseBounds F N s B full ∧
      ∃ L : Hypergraph (Cell r w × Fin N), LiftBounds F L s B full := by
  let s := width r N
  let B := bound r N s
  let w := slots full s B
  letI : NeZero N := ⟨by omega⟩
  have p : Params r N s B w full := ⟨hr, hn, rfl, rfl, rfl⟩
  exact ⟨base p, bounds p, lifted p⟩

end Sharp

end

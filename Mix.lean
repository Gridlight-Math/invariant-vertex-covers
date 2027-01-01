module

public import Std

@[expose] public section

/- A finite, explicitly weighted threshold construction. A Bag is a
   finite sum of atoms with natural-number multiplicities. -/
namespace Mix

def shift (h x : Nat) : Nat := (x + h) % (2*h + 1)

theorem shift_formula {h x : Nat} (hx : x ≤ 2*h) :
    shift h x = if x ≤ h then x + h else x - (h + 1) := by
  unfold shift
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem shift_bound {h x : Nat} : shift h x ≤ 2*h := by
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))

theorem legal {h x : Nat} (hx : x ≤ 2*h) :
    x + shift h x + (3*h - x - shift h x) = 3*h := by
  rw [shift_formula hx]
  split <;> omega

/- Sum over 0,...,n-1, and a direct reindexing argument via a double sum. -/
def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, g => total n g + g n

theorem total_add (n : Nat) (g k : Nat → Int) :
    total n (fun x => g x + k x) = total n g + total n k := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih]; omega

theorem total_const (n : Nat) (a : Int) : total n (fun _ => a) = n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Int.add_mul]

theorem total_swap (n : Nat) (p : Nat → Nat → Int) :
    ∀ m, total m (fun x => total n (p x)) = total n (fun y => total m (fun x => p x y)) := by
  intro m
  induction m with
  | zero => simp [total, total_const]
  | succ m ih =>
    change total m (fun x => total n (p x)) + total n (p m) =
      total n (fun y => total m (fun x => p x y) + p m y)
    rw [ih, total_add]

theorem total_single (n a : Nat) (g : Nat → Int) :
    total n (fun i => if i = a then g i else 0) = if a < n then g a else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    by_cases h : n = a
    · subst n; simp
    · rw [ite_eq_right h]
      split <;> split <;> omega

theorem total_congr (n : Nat) (g k : Nat → Int) (he : ∀ i, i < n → g i = k i) :
    total n g = total n k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,he n (by omega), ih (fun i hi => he i (by omega))]

theorem total_reindex (n : Nat) (F G : Nat → Nat) (g : Nat → Int)
    (hf : ∀ x, x < n → F x < n) (hg : ∀ y, y < n → G y < n)
    (inv : ∀ x y, x < n → y < n → (y = F x ↔ x = G y)) :
    total n (fun x => g (F x)) = total n g := by
  let p := fun x y => if y = F x then g y else 0
  calc
    _ = total n (fun x => total n (p x)) := by
      apply total_congr
      intro x hx
      simp only [p,total_single,ite_eq_left (hf x hx)]
    _ = total n (fun y => total n (fun x => p x y)) := total_swap n p n
    _ = total n g := by
      apply total_congr
      intro y hy
      have he : total n (fun x => p x y) =
          total n (fun x => if x = G y then g y else 0) := by
        apply total_congr
        intro x hx
        simp only [p,inv x y hx hy]
      rw [he, total_single n (G y) (fun _ => g y), ite_eq_left (hg y hy)]

def z (h x : Nat) := 3*h - x - shift h x

theorem shift_total (h : Nat) (g : Nat → Int) :
    total (2*h+1) (fun x => g (shift h x)) = total (2*h+1) g := by
  apply total_reindex _ _ (fun y => if y < h then y+h+1 else y-h)
  · intro x _; exact Nat.lt_succ_of_le shift_bound
  · intro y hy; split <;> omega
  · intro x y hx hy
    rw [shift_formula (by omega)]
    split <;> split <;> constructor <;> intro _ <;> omega

theorem z_total (h : Nat) (g : Nat → Int) :
    total (2*h+1) (fun x => g (z h x)) = total (2*h+1) g := by
  apply total_reindex _ _ (fun y => if y%2 = 0 then h-y/2 else 2*h-y/2)
  · intro x hx; unfold z; rw [shift_formula (by omega)]; split <;> omega
  · intro y hy; split <;> omega
  · intro x y hx hy
    unfold z
    rw [shift_formula (by omega)]
    split <;> split <;> constructor <;> intro _ <;> omega

 theorem total_mono {n : Nat} {g k : Nat → Int}
    (le : ∀ i, i < n → g i ≤ k i) : total n g ≤ total n k := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.add_le_add (ih (fun i hi => le i (by omega))) (le n (by omega))

theorem total_scale (n : Nat) (a : Int) (g : Nat → Int) :
    total n (fun i => a*g i) = a * total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,total,Int.mul_add]

inductive Bag (α : Type) where
  | atom (w : Nat) (x : α)
  | nil
  | add (u v : Bag α)

namespace Bag

variable {α β : Type}

def S : Bag α → (α → Int) → Int
  | atom w x, g => w * g x
  | nil, _ => 0
  | add u v, g => S u g + S v g

def mass (p : Bag α) : Int := p.S (fun _ => 1)

def Has : Bag α → α → Prop
  | atom w x, y => 0 < w ∧ y = x
  | nil, _ => False
  | add u v, y => Has u y ∨ Has v y

def bind : Bag α → (α → Bag β) → Bag β
  | atom w x, K => repeatN w (K x)
  | nil, _ => nil
  | add u v, K => add (bind u K) (bind v K)
where
  repeatN : Nat → Bag β → Bag β
    | 0, _ => nil
    | n+1, p => add (repeatN n p) p

def grid : Nat → (Nat → Bag α) → Bag α
  | 0, _ => nil
  | n+1, K => add (grid n K) (K n)

theorem S_add (p : Bag α) (f g : α → Int) :
    p.S (fun x => f x + g x) = p.S f + p.S g := by
  induction p with
  | nil => simp [S]
  | atom w x => simp [S,Int.mul_add]
  | add u v a b => simp only [S,a,b]; omega

theorem S_scale (p : Bag α) (a : Int) (g : α → Int) :
    p.S (fun x => a*g x) = a * p.S g := by
  induction p with
  | nil => simp [S]
  | atom w x => exact Int.mul_left_comm _ _ _
  | add u v i j => simp only [S,i,j,Int.mul_add]

theorem S_const (p : Bag α) (b : Int) : p.S (fun _ => b) = p.mass*b := by
  have a := S_scale p b (fun _ => 1)
  simp only [Int.mul_one] at a
  rw [a,Int.mul_comm]
  rfl

theorem S_repeat (p : Bag α) (n : Nat) (g : α → Int) :
    (bind.repeatN n p).S g = n*p.S g := by
  induction n with
  | zero => simp [S,bind.repeatN]
  | succ n ih => simp [S,bind.repeatN,ih,Int.add_mul]

theorem Has_repeat (p : Bag α) (n : Nat) (x : α) :
    (bind.repeatN n p).Has x ↔ 0 < n ∧ p.Has x := by
  induction n with
  | zero => simp [Has,bind.repeatN]
  | succ n ih => simp only [bind.repeatN,Has,ih]; simp

theorem S_bind (p : Bag α) (K : α → Bag β) (g : β → Int) :
    (p.bind K).S g = p.S (fun x => (K x).S g) := by
  induction p with
  | atom w x => simp [bind,S_repeat,S]
  | nil => rfl
  | add u v i j => simp only [bind,S,i,j]

theorem Has_bind (p : Bag α) (K : α → Bag β) (y : β) :
    (p.bind K).Has y ↔ ∃ x, p.Has x ∧ (K x).Has y := by
  induction p with
  | atom w x =>
    simp only [bind,Has_repeat,Has]
    constructor
    · rintro ⟨p,t⟩; exact ⟨x,⟨p,rfl⟩,t⟩
    · rintro ⟨y,⟨p,rfl⟩,t⟩; exact ⟨p,t⟩
  | nil => simp [bind,Has]
  | add u v i j =>
    simp only [bind,Has,i,j]
    constructor
    · rintro (⟨x,h,k⟩|⟨x,h,k⟩)
      · exact ⟨x,.inl h,k⟩
      · exact ⟨x,.inr h,k⟩
    · rintro ⟨x,h,k⟩
      exact h.elim (fun a => .inl ⟨x,a,k⟩) (fun a => .inr ⟨x,a,k⟩)

theorem S_grid (n : Nat) (K : Nat → Bag α) (g : α → Int) :
    (grid n K).S g = total n (fun x => (K x).S g) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [grid,S,ih,total]

theorem Has_grid (n : Nat) (K : Nat → Bag α) (y : α) :
    (grid n K).Has y ↔ ∃ x, x < n ∧ (K x).Has y := by
  induction n with
  | zero => simp [grid,Has]
  | succ n ih =>
    rw [grid,Has,ih]
    constructor
    · rintro (⟨x,h,k⟩|k)
      · exact ⟨x,by omega,k⟩
      · exact ⟨n,by omega,k⟩
    · rintro ⟨x,h,k⟩
      by_cases eq : x=n
      · subst x; exact .inr k
      · exact .inl ⟨x,by omega,k⟩

theorem S_congr (p : Bag α) (f g : α → Int) (he : ∀ x, p.Has x → f x = g x) :
    p.S f = p.S g := by
  induction p with
  | nil => rfl
  | atom w x =>
    cases w with
    | zero => simp [S]
    | succ n => rw [S,S,he x ⟨by omega,rfl⟩]
  | add u v i j =>
    rw [S,S,i (fun x h => he x (.inl h)),j (fun x h => he x (.inr h))]

theorem S_nonneg (p : Bag α) (g : α → Int) (h : ∀ x, p.Has x → 0 ≤ g x) :
    0 ≤ p.S g := by
  induction p with
  | nil => exact Int.le_refl _
  | atom w x =>
    cases w with
    | zero => simp [S]
    | succ n => exact Int.mul_nonneg (by omega) (h x ⟨by omega,rfl⟩)
  | add u v i j =>
    exact Int.add_nonneg (i (fun x hx => h x (.inl hx))) (j (fun x hx => h x (.inr hx)))

theorem S_zero (p : Bag α) (g : α → Int) (h : ∀ x, p.Has x → 0 ≤ g x) (e : p.S g = 0) :
    ∀ x, p.Has x → g x = 0 := by
  induction p with
  | nil => intro _ a; exact False.elim a
  | atom w x =>
    rintro y ⟨pos,rfl⟩
    exact Int.eq_of_mul_eq_mul_left (by omega : (w:Int) ≠ 0)
      (by rw [Int.mul_zero]; exact e)
  | add u v i j =>
    have a : ∀ x, u.Has x → 0 ≤ g x := fun x hx => h x (.inl hx)
    have c : ∀ x, v.Has x → 0 ≤ g x := fun x hx => h x (.inr hx)
    have q := S_nonneg u g a
    have t := S_nonneg v g c
    rw [S] at e
    rintro x (hx | hx)
    · exact i a (by omega) x hx
    · exact j c (by omega) x hx

end Bag

abbrev Tuple := Nat → Nat
def hits (n : Nat) (g : Nat → Int) (T : Tuple) := total n (fun i => g (T i))
def index (x : Nat) : Int := x

def cat (n : Nat) (T U : Tuple) : Tuple := fun i => if i < n then T i else U (i-n)

theorem hits_cat (n m : Nat) (g : Nat → Int) (T U : Tuple) :
    hits (n+m) g (cat n T U) = hits n g T + hits m g U := by
  unfold hits
  induction m with
  | zero =>
    simp only [Nat.add_zero,total,Int.add_zero]
    apply total_congr
    intro i hi
    simp [cat,hi]
  | succ m ih =>
    rw [Nat.add_succ,total,ih,total]
    simp [cat,Int.add_assoc,show ¬ n+m < n by omega]

def product (n : Nat) (p q : Bag Tuple) :=
  p.bind (fun T => q.bind (fun U => Bag.atom 1 (cat n T U)))

theorem product_mass (n : Nat) (p q : Bag Tuple) :
    (product n p q).mass = p.mass*q.mass := by
  unfold product Bag.mass
  simp only [Bag.S_bind,Bag.S,Int.natCast_one,Int.one_mul]
  exact Bag.S_const p (q.S (fun _ => 1))

theorem product_sum (n m : Nat) (p q : Bag Tuple) (g : Nat → Int) :
    (product n p q).S (hits (n+m) g) =
    q.mass*p.S (hits n g) + p.mass*q.S (hits m g) := by
  simp only [product,Bag.S_bind,Bag.S,Int.natCast_one,Int.one_mul,hits_cat]
  simp only [Bag.S_add,Bag.S_const,Bag.S_scale]

/-- A block contains a short endpoints d-1 and b long endpoints d.
    The aggregate identity holds for every integer-valued test function. -/
structure Block (d a b : Nat) where
  bag : Bag Tuple
  pos : 0 < bag.mass
  sum : ∀ T, bag.Has T →
    2*hits (a+b) index T = (a:Int)*((d:Int)-1) + (b:Int)*d
  pooled : ∀ g : Nat → Int,
    (d:Int)*((d:Int)+1)*bag.S (hits (a+b) g) =
    bag.mass * ((a:Int)*((d:Int)+1)*total d g + (b:Int)*d*total (d+1) g)

def Block.join {d a b c e : Nat} (p : Block d a b) (q : Block d c e) :
    Block d (a+c) (b+e) where
  bag := product (a+b) p.bag q.bag
  pos := by rw [product_mass]; exact Int.mul_pos p.pos q.pos
  sum := by
    intro T ht
    obtain ⟨U,hu,hv⟩ := (Bag.Has_bind _ _ _).mp ht
    obtain ⟨V,hv,ht⟩ := (Bag.Has_bind _ _ _).mp hv
    have eq : T = cat (a+b) U V := ht.2
    rw [eq,show a+c+(b+e)=a+b+(c+e) by omega,hits_cat]
    have s := p.sum _ hu
    have t := q.sum _ hv
    simp only [Int.natCast_add]
    grind
  pooled := by
    intro g
    rw [show a+c+(b+e)=a+b+(c+e) by omega,product_sum,product_mass]
    have s := p.pooled g
    have t := q.pooled g
    simp only [Int.natCast_add]
    grind

def Block.empty (d : Nat) : Block d 0 0 where
  bag := .atom 1 (fun _ => 0)
  pos := by decide
  sum := by intro _ _; simp [hits,total]
  pooled := by intro g; simp [hits,total,Bag.S]

structure EqualBlock (u n : Nat) where
  bag : Bag Tuple
  pos : 0 < bag.mass
  sum : ∀ T, bag.Has T → 2*hits n index T = (n:Int)*u
  pooled : ∀ g : Nat → Int,
    ((u:Int)+1)*bag.S (hits n g) = bag.mass * ((n:Int)*total (u+1) g)

def EqualBlock.short {u n : Nat} (p : EqualBlock u n) : Block (u+1) n 0 where
  bag := p.bag
  pos := p.pos
  sum := by
    intro T ht
    simpa using p.sum T ht
  pooled := by
    intro g
    have s := p.pooled g
    simp only [Int.natCast_succ,Nat.add_zero,Int.natCast_zero]
    grind

def EqualBlock.long {u n : Nat} (p : EqualBlock u n) : Block u 0 n where
  bag := p.bag
  pos := p.pos
  sum := by
    intro T ht
    simpa using p.sum T ht
  pooled := by
    intro g
    have s := p.pooled g
    simp only [Nat.zero_add,Int.natCast_zero]
    grind

def pairT (x y : Nat) : Tuple := fun i => if i=0 then x else y
def tripleT (x y z : Nat) : Tuple := fun i => if i=0 then x else if i=1 then y else z

theorem pair_hits (x y : Nat) (g : Nat → Int) :
    hits 2 g (pairT x y) = g x + g y := by simp [hits,pairT,total]

theorem triple_hits (x y z : Nat) (g : Nat → Int) :
    hits 3 g (tripleT x y z) = g x + g y + g z := by simp [hits,tripleT,total]

def uniform (n : Nat) (p : Nat → Tuple) := Bag.grid n (fun x => Bag.atom 1 (p x))

theorem uniform_mass (n : Nat) (p : Nat → Tuple) :
    (uniform n p).mass = n := by
  simp only [uniform,Bag.mass,Bag.S_grid,Bag.S,total_const,Int.natCast_one,Int.mul_one]

theorem uniform_sum (n : Nat) (p : Nat → Tuple) (g : Tuple → Int) :
    (uniform n p).S g = total n (fun i => g (p i)) := by
  simp only [uniform,Bag.S_grid,Bag.S,Int.natCast_one,Int.one_mul]

def pairs (u : Nat) : EqualBlock u 2 where
  bag := uniform (u+1) (fun x => pairT x (u-x))
  pos := by rw [uniform_mass]; omega
  sum := by
    intro T ht
    obtain ⟨x,hx,ht⟩ := (Bag.Has_grid _ _ _).mp ht
    rw [show T = pairT x (u-x) from ht.2,pair_hits]
    unfold index
    omega
  pooled := by
    intro g
    have r : total (u+1) (fun x => g (u-x)) = total (u+1) g := by
      apply total_reindex _ _ (fun y => u-y)
      · intro x _; omega
      · intro x _; omega
      · intro x y hx hy; constructor <;> intro _ <;> omega
    rw [uniform_mass,uniform_sum]
    simp only [pair_hits,total_add,r,Int.natCast_succ]
    grind

def triple (h : Nat) : EqualBlock (2*h) 3 where
  bag := uniform (2*h+1) (fun x => tripleT x (shift h x) (z h x))
  pos := by rw [uniform_mass]; omega
  sum := by
    intro T ht
    obtain ⟨x,hx,ht⟩ := (Bag.Has_grid _ _ _).mp ht
    rw [show T = tripleT x (shift h x) (z h x) from ht.2,triple_hits]
    have a : x+shift h x+z h x=3*h := legal (by omega)
    unfold index
    omega
  pooled := by
    intro g
    rw [uniform_mass,uniform_sum]
    simp only [triple_hits,total_add,shift_total,z_total,Int.natCast_succ]
    grind

def avg (D : Int) (w : Nat → Int) (move : Nat → Nat) (g : Nat → Int) (x : Nat) :=
  (D - w x) * g x + w x * g (move x)

def plusW (x : Nat) : Int := (x:Int) + 1
def minusW (x : Nat) : Int := x

theorem avg_plus (n : Nat) (D : Int) (g : Nat → Int) :
    total n (avg D plusW Nat.succ g) = (D-1)*total n g + n*g n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,total]
    simp only [avg,plusW,Int.natCast_succ,Nat.succ_eq_add_one,Int.add_mul,Int.sub_mul,Int.mul_add,Int.one_mul]
    omega

theorem avg_minus (n : Nat) (D : Int) (g : Nat → Int) :
    total (n+1) (avg D minusW (fun x => x-1) g) =
    (D+1)*total n g + (D-n)*g n := by
  induction n with
  | zero => simp [total,avg,minusW]
  | succ n ih =>
    rw [total,ih,total]
    simp only [avg,minusW,Int.natCast_succ,Nat.add_sub_cancel,Int.add_mul,Int.sub_mul,
      Int.mul_add,Int.one_mul]
    omega

/-- The weighted contribution of one coordinate is averaged over all
    2h+1 positions. C is the coefficient at the first omitted threshold. -/
structure Rule (h : Nat) where
  d : Nat
  R : Nat
  D : Int
  A : Int
  C : Int
  w : Nat → Int
  move : Nat → Nat
  Cnn : 0 ≤ C
  gap : C < A
  nn : ∀ x, 0 ≤ w x
  weights : ∀ x y z : Nat, x+y+z = 3*h → w x + w y + w z = D
  legalMove : ∀ x y z : Nat, x+y+z = 3*h → 0 < w x → move x + y + z = R
  aggregate : ∀ g : Nat → Int, total (2*h+1) (avg D w move g) =
    A * total d g + C * g d

def plusRule (h : Nat) : Rule h where
  d := 2*h+1
  R := 3*h+1
  D := 3*(h:Int)+3
  A := 3*(h:Int)+2
  C := 2*(h:Int)+1
  w := plusW
  move := Nat.succ
  Cnn := by omega
  gap := by omega
  nn := by intro x; unfold plusW; omega
  weights := by intro x y z e; unfold plusW; omega
  legalMove := by intro x y z e _; omega
  aggregate := by
    intro g
    rw [avg_plus,show 3*(h:Int)+3-1=3*(h:Int)+2 by omega,
      show ((2*h+1 : Nat):Int)=2*(h:Int)+1 by omega]

def minusRule (h : Nat) : Rule h where
  d := 2*h
  R := 3*h-1
  D := 3*(h:Int)
  A := 3*(h:Int)+1
  C := (h:Int)
  w := minusW
  move := fun x => x-1
  Cnn := by omega
  gap := by omega
  nn := by intro x; unfold minusW; omega
  weights := by intro x y z e; unfold minusW; omega
  legalMove := by intro x y z e pos; unfold minusW at pos; omega
  aggregate := by
    intro g
    rw [avg_minus,show 3*(h:Int)-((2*h : Nat):Int)=(h:Int) by omega]

variable {h : Nat}

def Rule.weightNat (R : Rule h) (x : Nat) := (R.w x).toNat

theorem Rule.weight_cast (R : Rule h) (x : Nat) : (R.weightNat x : Int) = R.w x :=
  Int.toNat_of_nonneg (R.nn x)

def movedRow (R : Rule h) (x y t : Nat) : Bag Tuple :=
  .add (.add (.atom (R.weightNat x) (tripleT (R.move x) y t))
             (.atom (R.weightNat y) (tripleT x (R.move y) t)))
       (.atom (R.weightNat t) (tripleT x y (R.move t)))

def moves (R : Rule h) : Bag Tuple :=
  Bag.grid (2*h+1) (fun x => movedRow R x (shift h x) (z h x))

theorem moved_mass (R : Rule h) :
    (moves R).mass = ((2*h+1:Nat):Int)*R.D := by
  unfold moves Bag.mass
  rw [Bag.S_grid,← total_const]
  apply total_congr
  intro x hx
  simp only [movedRow,Bag.S,Rule.weight_cast,Int.mul_one]
  exact R.weights _ _ _ (legal (by omega : x≤2*h))

theorem moved_legal (R : Rule h) (T : Tuple) (ht : (moves R).Has T) :
    hits 3 index T = R.R := by
  obtain ⟨x,hx,t⟩ := (Bag.Has_grid _ _ _).mp ht
  have s : x + shift h x + z h x = 3*h := legal (by omega)
  simp only [movedRow,Bag.Has,Rule.weightNat] at t
  rcases t with ((⟨p,rfl⟩|⟨p,rfl⟩)|⟨p,rfl⟩) <;> rw [triple_hits] <;> unfold index
  · have a := R.legalMove x (shift h x) (z h x) s (by omega)
    omega
  · have a := R.legalMove (shift h x) x (z h x) (by omega) (by omega)
    omega
  · have a := R.legalMove (z h x) x (shift h x) (by omega) (by omega)
    omega

def test (g : Nat → Int) (i : Nat) (T : Tuple) := g (T i)

theorem moved_test (R : Rule h) (g : Nat → Int) (i : Nat) (hi : i < 3) :
    (moves R).S (test g i) = R.A * total R.d g + R.C * g R.d := by
  rw [moves,Bag.S_grid,← R.aggregate g]
  have hi3 : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hi3 with rfl|rfl|rfl
  · apply total_congr
    intro x hx
    have w := R.weights x (shift h x) (z h x) (legal (by omega))
    simp only [movedRow,Bag.S,Rule.weight_cast,test,tripleT,ite_eq_left,avg]
    rw [← w]
    grind
  · rw [← shift_total h (avg R.D R.w R.move g)]
    apply total_congr
    intro x hx
    have w := R.weights x (shift h x) (z h x) (legal (by omega))
    simp [movedRow,Bag.S,Rule.weight_cast,test,tripleT,avg]
    rw [← w]
    grind
  · rw [← z_total h (avg R.D R.w R.move g)]
    apply total_congr
    intro x hx
    have w := R.weights x (shift h x) (z h x) (legal (by omega))
    simp [movedRow,Bag.S,Rule.weight_cast,test,tripleT,avg]
    rw [← w]
    grind

theorem moved_pooled (R : Rule h) (g : Nat → Int) :
    (moves R).S (hits 3 g) = 3*(R.A * total R.d g + R.C * g R.d) := by
  have e : hits 3 g = fun T => test g 0 T + test g 1 T + test g 2 T := by
    funext T
    simp [hits,total,test]
  rw [e,Bag.S_add,Bag.S_add,moved_test _ _ 0 (by decide),moved_test _ _ 1 (by decide),
    moved_test _ _ 2 (by decide)]
  omega

def plusTriple (h : Nat) : Block (2*h+1) 1 2 where
  bag := moves (plusRule h)
  pos := by
    rw [moved_mass]
    apply Int.mul_pos (by omega)
    change 0 < 3*(h:Int)+3
    omega
  sum := by
    intro T ht
    rw [show 1+2=3 by decide,moved_legal _ _ ht]
    simp only [plusRule]
    omega
  pooled := by
    intro g
    rw [show 1+2=3 by decide,moved_pooled,moved_mass]
    simp only [plusRule]
    have e : total (2*h+1+1) g = total (2*h+1) g + g (2*h+1) := rfl
    rw [e]
    grind

def minusTriple (h : Nat) (hh : 1 ≤ h) : Block (2*h) 2 1 where
  bag := moves (minusRule h)
  pos := by
    rw [moved_mass]
    apply Int.mul_pos (by omega)
    change 0 < 3*(h:Int)
    omega
  sum := by
    intro T ht
    rw [show 2+1=3 by decide,moved_legal _ _ ht]
    simp only [minusRule]
    omega
  pooled := by
    intro g
    rw [show 2+1=3 by decide,moved_pooled,moved_mass]
    simp only [minusRule]
    have e : total (2*h+1) g = total (2*h) g + g (2*h) := rfl
    rw [e]
    grind

/-- Each coordinate of the moved triple itself has the claimed
    one-third / two-thirds mixture, with denominators cleared. -/
theorem mixed_plus (h i : Nat) (hi : i<3) (g : Nat → Int) :
    3*((2*h+1:Nat):Int)*((2*h+2:Nat):Int)*(moves (plusRule h)).S (test g i) =
    (moves (plusRule h)).mass *
      (((2*h+2:Nat):Int)*total (2*h+1) g + 2*((2*h+1:Nat):Int)*total (2*h+2) g) := by
  rw [moved_test _ _ _ hi,moved_mass]
  simp only [plusRule]
  have e : total (2*h+2) g = total (2*h+1) g + g (2*h+1) := rfl
  rw [e]
  grind

theorem mixed_minus (h i : Nat) (hi : i<3) (g : Nat → Int) :
    3*((2*h+1:Nat):Int)*((2*h:Nat):Int)*(moves (minusRule h)).S (test g i) =
    (moves (minusRule h)).mass *
      (((2*h:Nat):Int)*total (2*h+1) g + 2*((2*h+1:Nat):Int)*total (2*h) g) := by
  rw [moved_test _ _ _ hi,moved_mass]
  simp only [minusRule]
  have e : total (2*h+1) g = total (2*h) g + g (2*h) := rfl
  rw [e]
  grind

def Block.copies {d a b : Nat} (p : Block d a b) (n : Nat) : Block d (n*a) (n*b) := by
  induction n with
  | zero => simpa using Block.empty d
  | succ n ih => simpa only [Nat.succ_mul] using ih.join p

def paired (d a b : Nat) (hd : 1 ≤ d) (ha : a%2=0) (hb : b%2=0) : Block d a b := by
  have L : Block d 2 0 := by
    have p := (pairs (d-1)).short
    rwa [Nat.sub_add_cancel hd] at p
  have p := (L.copies (a/2)).join ((pairs d).long.copies (b/2))
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,show a/2*2=a by omega,
    show b/2*2=b by omega] using p

theorem parity (d a b : Nat) (hd : 1 ≤ d) (ev : (a*(d-1)+b*d)%2=0) :
    (d%2=0 ∧ a%2=0) ∨ (d%2=1 ∧ b%2=0) := by
  rw [Nat.add_mod,Nat.mul_mod a,Nat.mul_mod b] at ev
  by_cases e : d%2=0
  · rw [e,show (d-1)%2=1 by omega] at ev
    simp at ev
    exact .inl ⟨e,by omega⟩
  · rw [show d%2=1 by omega,show (d-1)%2=0 by omega] at ev
    simp at ev
    exact .inr ⟨by omega,by omega⟩

/-- Any admissible multiplicities split into pairs and at most one
    triple, including a single zero endpoint and the minimal r=2 case. -/
def assemble (d a b : Nat) (hd : 1 ≤ d) (size : 2 ≤ a+b)
    (ev : (a*(d-1)+b*d)%2=0) : Block d a b := by
  have par := parity d a b hd ev
  by_cases E : a%2=0 ∧ b%2=0
  · exact paired d a b hd E.1 E.2
  by_cases A : a%2=1
  · have ed : 2*(d/2)+1 = d := by omega
    by_cases many : 3 ≤ a
    · have t := (triple (d/2)).short
      rw [ed] at t
      have ans := t.join (paired d (a-3) b hd (by omega) (by omega))
      rwa [show 3+(a-3)=a by omega,Nat.zero_add] at ans
    · have t := plusTriple (d/2)
      rw [ed] at t
      have ans := t.join (paired d (a-1) (b-2) hd (by omega) (by omega))
      rwa [show 1+(a-1)=a by omega,show 2+(b-2)=b by omega] at ans
  · have ed : 2*(d/2) = d := by omega
    by_cases many : 3 ≤ b
    · have t := (triple (d/2)).long
      rw [ed] at t
      have ans := t.join (paired d a (b-3) hd (by omega) (by omega))
      rwa [Nat.zero_add,show 3+(b-3)=b by omega] at ans
    · have t := minusTriple (d/2) (by omega)
      rw [ed] at t
      have ans := t.join (paired d (a-2) (b-1) hd (by omega) (by omega))
      rwa [show 2+(a-2)=a by omega,show 1+(b-1)=b by omega] at ans

def width (r N : Nat) := 2*(N-1)/r+1
def rem (r N : Nat) := 2*(N-1)%r

theorem dimensions (r N : Nat) (hr : 2 ≤ r) :
    (r-rem r N)+rem r N = r ∧ rem r N < r ∧ 1 ≤ width r N ∧
    (r-rem r N)*(width r N-1)+rem r N*width r N = 2*(N-1) := by
  have hm : rem r N < r := Nat.mod_lt _ (by omega)
  refine ⟨by omega,hm,Nat.succ_pos _,?_⟩
  unfold width
  rw [Nat.add_sub_cancel,Nat.mul_add, Nat.mul_one,← Nat.add_assoc,← Nat.add_mul,
      Nat.sub_add_cancel (Nat.le_of_lt hm),Nat.add_comm]
  exact Nat.mod_add_div _ _

def groups (r N : Nat) (hr : 2 ≤ r) : Block (width r N) (r-rem r N) (rem r N) := by
  have s := dimensions r N hr
  apply assemble _ _ _ s.2.2.1 (by omega)
  rw [s.2.2.2]
  omega

/- All permutations can occur. A permutation and its inverse are
   represented by two finite tables. Invalid tables have no weight. -/
def Rev (r : Nat) (p q : Tuple) : Prop :=
  ∀ i : Fin r, p i.val < r ∧ q i.val < r ∧ q (p i.val) = i.val ∧ p (q i.val) = i.val

instance (r : Nat) (p q : Tuple) : Decidable (Rev r p q) := by
  unfold Rev
  infer_instance

theorem Rev.reindex {r : Nat} {p q : Tuple} (e : Rev r p q) (g : Nat → Int) :
    total r (fun i => g (p i)) = total r g := by
  apply total_reindex r p q
  · intro i hi; exact (e ⟨i,hi⟩).1
  · intro i hi; exact (e ⟨i,hi⟩).2.1
  · intro i j hi hj
    constructor
    · intro eq; rw [eq]; exact (e ⟨i,hi⟩).2.2.1.symm
    · intro eq; rw [eq]; exact (e ⟨j,hj⟩).2.2.2.symm

def trunc (n : Nat) (p : Tuple) : Tuple := fun i => if i<n then p i else 0

def tables (r : Nat) : Nat → Bag Tuple
  | 0 => .atom 1 (fun _ => 0)
  | n+1 => (tables r n).bind (fun T => uniform r (fun x i => if i=n then x else T i))

theorem tables_has (r n : Nat) (p : Tuple) (hp : ∀ i, i<n → p i < r) :
    (tables r n).Has (trunc n p) := by
  induction n with
  | zero => simp [tables,Bag.Has]; funext i; simp [trunc]
  | succ n ih =>
    rw [tables,Bag.Has_bind]
    refine ⟨trunc n p,ih (fun i hi => hp i (by omega)),?_⟩
    apply (Bag.Has_grid _ _ _).mpr
    refine ⟨p n,hp n (by omega),by decide,?_⟩
    funext i
    simp only [trunc]
    by_cases e : i=n
    · subst i; simp
    · simp only [ite_eq_right e,show (i<n+1) = (i<n) by exact propext (by omega)]

def perms (r : Nat) := (tables r r).bind (fun p =>
  (tables r r).bind (fun q => if Rev r p q then Bag.atom 1 p else Bag.nil))

theorem perms_valid (r : Nat) (p : Tuple) (hp : (perms r).Has p) :
    ∃ q, Rev r p q := by
  rw [perms,Bag.Has_bind] at hp
  obtain ⟨p',_,h⟩ := hp
  rw [Bag.Has_bind] at h
  obtain ⟨q,_,t⟩ := h
  split at t
  · rename_i valid
    have e : p=p' := t.2
    exact ⟨q,e.symm ▸ valid⟩
  · exact False.elim t

theorem perms_all {r : Nat} {p q : Tuple} (H : Rev r p q) : (perms r).Has (trunc r p) := by
  have t : Rev r (trunc r p) (trunc r q) := by
    intro i
    have a := H i
    simpa only [trunc,ite_eq_left i.isLt,ite_eq_left a.1,ite_eq_left a.2.1] using a
  rw [perms,Bag.Has_bind]
  refine ⟨trunc r p,tables_has r r p (fun i hi => (H ⟨i,hi⟩).1),?_⟩
  rw [Bag.Has_bind]
  refine ⟨trunc r q,tables_has r r q (fun i hi => (H ⟨i,hi⟩).2.1),?_⟩
  rw [ite_eq_left t]
  exact ⟨by decide,rfl⟩

theorem perms_pos (r : Nat) : 0 < (perms r).mass := by
  have h : Rev r id id := fun i => ⟨i.isLt,i.isLt,rfl,rfl⟩
  have t := perms_all h
  have nn : ∀ x, (perms r).Has x → 0 ≤ (fun _ => (1:Int)) x := fun _ _ => (by decide : (0:Int) ≤ 1)
  have ge := (perms r).S_nonneg _ nn
  by_cases pos : 0 < (perms r).mass
  · exact pos
  · unfold Bag.mass at pos
    have z := (perms r).S_zero _ nn (by omega) _ t
    exact False.elim ((by decide : (1:Int) ≠ 0) z)

def rot (r i j : Nat) := if i+j < r then i+j else i+j-r

theorem rot_total (r i : Nat) (hi : i<r) (g : Nat → Int) :
    total r (fun j => g (rot r i j)) = total r g := by
  apply total_reindex _ _ (fun y => if i≤y then y-i else r+y-i)
  · intro j hj; unfold rot; split <;> omega
  · intro y hy; split <;> omega
  · intro j y hj hy
    unfold rot
    split <;> split <;> constructor <;> intro _ <;> omega

theorem rot_comm (r i j : Nat) : rot r i j = rot r j i := by
  unfold rot
  rw [Nat.add_comm]

def shuffle (r : Nat) (T : Tuple) := (perms r).bind
  (fun p => uniform r (fun j i => T (p (rot r j i))))

theorem shuffle_mass (r : Nat) (T : Tuple) :
    (shuffle r T).mass = (perms r).mass * r := by
  unfold shuffle Bag.mass
  rw [Bag.S_bind]
  change (perms r).S (fun p => (uniform r (fun j i => T (p (rot r j i)))).mass) = _
  simp only [uniform_mass,Bag.S_const,Int.mul_one]

theorem shuffle_has {r : Nat} (hr : 0<r) (T : Tuple) {p q : Tuple} (H : Rev r p q) :
    (shuffle r T).Has (fun i => T (trunc r p (rot r 0 i))) := by
  rw [shuffle,Bag.Has_bind]
  refine ⟨trunc r p,perms_all H,?_⟩
  apply (Bag.Has_grid _ _ _).mpr
  exact ⟨0,hr,by decide,rfl⟩

theorem shuffle_hits (r : Nat) (T U : Tuple) (hu : (shuffle r T).Has U) (g : Nat → Int) :
    hits r g U = hits r g T := by
  rw [shuffle,Bag.Has_bind] at hu
  obtain ⟨p,hp,t⟩ := hu
  obtain ⟨q,rev⟩ := perms_valid _ _ hp
  obtain ⟨j,hj,eq⟩ := (Bag.Has_grid _ _ _).mp t
  rw [show U = fun i => T (p (rot r j i)) from eq.2]
  exact (rot_total r j hj (fun i => g (T (p i)))).trans (rev.reindex (fun i => g (T i)))

theorem shuffle_test (r : Nat) (T : Tuple) (g : Nat → Int) (i : Nat) (hi : i<r) :
    (shuffle r T).S (test g i) = (perms r).mass * hits r g T := by
  rw [shuffle,Bag.S_bind,← Bag.S_const]
  apply Bag.S_congr
  intro p hp
  obtain ⟨q,rev⟩ := perms_valid _ _ hp
  rw [uniform_sum]
  calc
    _ = total r (fun j => g (T (p (rot r i j)))) := by
      apply total_congr
      intro j _
      unfold test
      rw [rot_comm]
    _ = hits r g T := (rot_total r i hi (fun j => g (T (p j)))).trans
      (rev.reindex (fun j => g (T j)))

def den (r d : Nat) := (r:Int)*d*((d:Int)+1)
def num (r d l : Nat) := ((r:Int)-l)*((d:Int)+1) + (l:Int)*d

structure Law (r N : Nat) where
  bag : Bag Tuple
  pos : 0 < bag.mass
  legal : ∀ T, bag.Has T → hits r index T = ((N-1:Nat):Int)
  marginal : ∀ i, i<r → ∀ g : Nat → Int,
    den r (width r N) * bag.S (test g i) =
    bag.mass * (((r:Int)-rem r N)*((width r N:Int)+1)*total (width r N) g +
      (rem r N:Int)*width r N*total (width r N+1) g)

theorem shuffle_product_mass (p : Bag Tuple) (r : Nat) :
    (p.bind (shuffle r)).mass = p.mass * ((perms r).mass * r) := by
  change (p.bind (shuffle r)).S (fun _ => 1) = _
  rw [Bag.S_bind]
  change p.S (fun T => (shuffle r T).mass) = _
  simp only [shuffle_mass,Bag.S_const]

theorem shuffle_product_test (p : Bag Tuple) (r : Nat) (i : Nat) (hi : i<r) (g : Nat → Int) :
    (p.bind (shuffle r)).S (test g i) = (perms r).mass * p.S (hits r g) := by
  rw [Bag.S_bind]
  simp only [shuffle_test r _ g i hi,Bag.S_scale]

def symmetrize (r N : Nat) (hr : 2 ≤ r)
    (B : Block (width r N) (r-rem r N) (rem r N)) : Law r N where
  bag := B.bag.bind (shuffle r)
  pos := by
    rw [shuffle_product_mass]
    exact Int.mul_pos B.pos (Int.mul_pos (perms_pos r) (by omega))
  legal := by
    intro T ht
    obtain ⟨U,hu,t⟩ := (Bag.Has_bind _ _ _).mp ht
    rw [shuffle_hits r U T t index]
    have e := B.sum U hu
    obtain ⟨s,_,d,a⟩ := dimensions r N hr
    rw [s] at e
    have id : ((width r N-1:Nat):Int) = (width r N:Int)-1 := by omega
    have c := congrArg (fun x : Nat => (x:Int)) a
    simp only [Int.natCast_add,Int.natCast_mul,id] at c
    omega
  marginal := by
    intro i hi g
    rw [shuffle_product_mass,shuffle_product_test _ _ _ hi]
    have e := B.pooled g
    obtain ⟨s,l,_,_⟩ := dimensions r N hr
    rw [s,show ((r-rem r N:Nat):Int) = (r:Int)-rem r N by omega] at e
    unfold den
    grind

def mixture (r N : Nat) (hr : 2 ≤ r) : Law r N :=
  symmetrize r N hr (groups r N hr)

theorem support_orders {r N : Nat} (hr : 2 ≤ r) {T p q : Tuple}
    (ht : (groups r N hr).bag.Has T) (perm : Rev r p q) :
    ∃ U, (mixture r N hr).bag.Has U ∧ ∀ i, i<r → U i = T (p i) := by
  refine ⟨fun i => T (trunc r p (rot r 0 i)),?_,?_⟩
  · exact (Bag.Has_bind _ _ _).mpr ⟨T,ht,shuffle_has (by omega) _ perm⟩
  · intro i hi; simp [trunc,rot,hi]

/- Exact rounding identity, for finite vertex lists of any universe. -/
variable {r N : Nat}

def P (r N : Nat) := num r (width r N) (rem r N)
def Q (r N : Nat) := den r (width r N)

theorem posQ (r N : Nat) (hr : 2 ≤ r) : 0 < Q r N := by
  have d := (dimensions r N hr).2.2.1
  exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)

theorem posP (r N : Nat) (hr : 2 ≤ r) : 0 < P r N := by
  have dim := dimensions r N hr
  have a := Int.mul_pos (show 0 < (r:Int)-rem r N by omega)
    (show 0 < (width r N:Int)+1 by omega)
  have u := Int.mul_nonneg (show 0 ≤ (rem r N:Int) by omega)
    (show 0 ≤ (width r N:Int) by omega)
  unfold P num
  omega

theorem P_formula (r N : Nat) (hr : 2 ≤ r) :
    P r N = 2*((r:Int)*width r N - ((N-1:Nat):Int)) := by
  obtain ⟨s,l,d,e⟩ := dimensions r N hr
  have c := congrArg (fun x : Nat => (x:Int)) e
  have w : ((width r N-1:Nat):Int) = (width r N:Int)-1 := by omega
  have a : ((r-rem r N : Nat):Int) = (r:Int)-rem r N := by omega
  simp only [Int.natCast_add,Int.natCast_mul,w,a] at c
  unfold P num
  grind

theorem gap_pos (hr : 2 ≤ r) {j : Nat} (hj : width r N < j) :
    0 < P r N * j - Q r N := by
  have dim := dimensions r N hr
  have a := Int.mul_pos (show 0 < (r:Int)-rem r N by omega)
    (show 0 < (width r N:Int)+1 by omega)
  have e : P r N * ((width r N:Int)+1) - Q r N =
      ((r:Int)-rem r N)*((width r N:Int)+1) := by
    unfold P Q num den
    grind
  have u := Int.mul_le_mul_of_nonneg_left
    (show (width r N:Int)+1 ≤ j by omega) (Int.le_of_lt (posP r N hr))
  omega

def gap (r N j : Nat) : Int :=
  if j ≤ width r N then 0 else P r N * j - Q r N

theorem gap_nn (hr : 2 ≤ r) (j : Nat) : 0 ≤ gap r N j := by
  unfold gap
  split
  · exact Int.le_refl _
  · exact Int.le_of_lt (gap_pos hr (by omega))

theorem gap_zero (hr : 2 ≤ r) (j : Nat) : gap r N j = 0 ↔ j ≤ width r N := by
  unfold gap
  split
  · simp_all
  · have h := gap_pos (N := N) (j := j) hr (by omega)
    constructor <;> intro _ <;> omega

def above (j t : Nat) : Int := if t < j then 1 else 0

theorem above_total (j n : Nat) : total n (above j) = ((min j n : Nat):Int) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih]; unfold above; split <;> omega

theorem Law.one (L : Law r N) (i : Fin r) (j : Nat) :
    Q r N * L.bag.S (test (above j) i.val) =
      L.bag.mass * (P r N * j - gap r N j) := by
  have m := L.marginal i.val i.isLt (above j)
  rw [above_total,above_total] at m
  unfold gap
  split
  · rename_i low
    rw [Nat.min_eq_left low,Nat.min_eq_left (by omega)] at m
    unfold Q P num
    rw [m]
    grind
  · rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)] at m
    unfold Q
    rw [m]
    unfold den
    grind

universe u
variable {V : Type u}

def weight : List V → (V → Nat) → Int
  | [], _ => 0
  | v :: vs, a => a v + weight vs a

def excess (r N : Nat) : List V → (V → Nat) → Int
  | [], _ => 0
  | v :: vs, a => gap r N (a v) + excess r N vs a

def rounded : List V → (V → Fin r) → (V → Nat) → Tuple → Int
  | [], _, _, _ => 0
  | v :: vs, part, a, T => test (above (a v)) (part v).val T + rounded vs part a T

theorem excess_nn (hr : 2 ≤ r) (vs : List V) (a : V → Nat) : 0 ≤ excess r N vs a := by
  induction vs with
  | nil => exact Int.le_refl _
  | cons v vs ih => exact Int.add_nonneg (gap_nn hr _) ih

theorem excess_zero (hr : 2 ≤ r) (vs : List V) (a : V → Nat) :
    excess r N vs a = 0 ↔ ∀ v ∈ vs, a v ≤ width r N := by
  induction vs with
  | nil => simp [excess]
  | cons v vs ih =>
    have u := gap_nn (N := N) hr (a v)
    have t := excess_nn (N := N) hr vs a
    rw [excess,List.forall_mem_cons,← gap_zero hr,← ih]
    constructor
    · intro _; constructor <;> omega
    · rintro ⟨_,_⟩; omega

theorem Law.expected (L : Law r N) (vs : List V) (part : V → Fin r) (a : V → Nat) :
    Q r N * L.bag.S (rounded vs part a) =
      L.bag.mass * (P r N * weight vs a - excess r N vs a) := by
  induction vs with
  | nil =>
    change Q r N * L.bag.S (fun _ => 0) = _
    simp [Bag.S_const,weight,excess]
  | cons v vs ih =>
    have e : rounded (v::vs) part a =
        fun T => test (above (a v)) (part v).val T + rounded vs part a T := by
      funext T; rfl
    rw [e,Bag.S_add,Int.mul_add,L.one,ih,weight,excess]
    grind

/-- Exact deficit with both expectation and p denominators cleared. -/
theorem Law.deficit (L : Law r N) (vs : List V) (part : V → Fin r) (a : V → Nat) (b : Int) :
    L.bag.mass * (P r N * weight vs a - Q r N * b) =
      L.bag.mass * excess r N vs a +
      Q r N * L.bag.S (fun T => rounded vs part a T - b) := by
  have eq : L.bag.S (fun T => rounded vs part a T - b) =
      L.bag.S (rounded vs part a) + L.bag.mass * (-b) := by
    simp only [Int.sub_eq_add_neg]
    rw [Bag.S_add,Bag.S_const]
  rw [eq]
  have u := L.expected vs part a
  grind

theorem Law.bound (L : Law r N) (hr : 2 ≤ r) (vs : List V) (part : V → Fin r)
    (a : V → Nat) (b : Int) (lower : ∀ T, L.bag.Has T → b ≤ rounded vs part a T) :
    Q r N * b ≤ P r N * weight vs a := by
  have nn := L.bag.S_nonneg (fun T => rounded vs part a T - b)
    (fun T ht => Int.sub_nonneg_of_le (lower T ht))
  have u := Int.mul_nonneg (Int.le_of_lt L.pos) (excess_nn (N := N) hr vs a)
  have v := Int.mul_nonneg (Int.le_of_lt (posQ r N hr)) nn
  apply Int.le_of_sub_nonneg
  apply Int.le_of_mul_le_mul_left _ L.pos
  rw [Int.mul_zero,L.deficit vs part a b]
  exact Int.add_nonneg u v

theorem Law.equality (L : Law r N) (hr : 2 ≤ r) (vs : List V) (part : V → Fin r)
    (a : V → Nat) (b : Int) (lower : ∀ T, L.bag.Has T → b ≤ rounded vs part a T) :
    P r N * weight vs a = Q r N * b ↔
      (∀ v ∈ vs, a v ≤ width r N) ∧ (∀ T, L.bag.Has T → rounded vs part a T = b) := by
  have u := L.deficit vs part a b
  rw [← excess_zero hr]
  constructor
  · intro eq
    have nonnegative : ∀ T, L.bag.Has T → 0 ≤ rounded vs part a T - b :=
      fun T ht => Int.sub_nonneg_of_le (lower T ht)
    have nn := L.bag.S_nonneg _ nonnegative
    have v := Int.mul_nonneg (Int.le_of_lt L.pos) (excess_nn (N := N) hr vs a)
    have w := Int.mul_nonneg (Int.le_of_lt (posQ r N hr)) nn
    rw [eq,Int.sub_self,Int.mul_zero] at u
    constructor
    · apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt L.pos)
      rw [Int.mul_zero]
      omega
    · have z : L.bag.S (fun T => rounded vs part a T - b) = 0 := by
        apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (posQ r N hr))
        rw [Int.mul_zero]
        omega
      intro T ht
      exact Int.sub_eq_zero.mp (L.bag.S_zero _ nonnegative z T ht)
  · rintro ⟨x,y⟩
    have z := L.bag.S_congr (fun T => rounded vs part a T - b) (fun _ => 0)
      (fun T ht => Int.sub_eq_zero.mpr (y T ht))
    rw [x,z,Bag.S_const,Int.mul_zero,Int.mul_zero,Int.add_zero] at u
    apply Int.sub_eq_zero.mp
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt L.pos)
    rwa [Int.mul_zero]

def point (j t : Nat) : Int := if t=j then 1 else 0

theorem point_total (j n : Nat) : total n (point j) = if j<n then (1:Int) else 0 :=
  total_single n j (fun _ => 1)

theorem Law.atom (L : Law r N) (i : Fin r) (j : Nat) :
    Q r N * L.bag.S (test (point j) i.val) =
    L.bag.mass * (if j<width r N then P r N else if j=width r N then
      (rem r N:Int)*width r N else 0) := by
  have m := L.marginal i.val i.isLt (point j)
  rw [point_total,point_total] at m
  unfold Q P num
  rw [m]
  split
  · rw [ite_eq_left (by omega),Int.mul_one,Int.mul_one]
  · by_cases e : j=width r N
    · rw [ite_eq_left e,ite_eq_left (by omega),Int.mul_zero,Int.zero_add,Int.mul_one]
    · rw [ite_eq_right e,ite_eq_right (by omega),Int.mul_zero,Int.mul_zero,Int.zero_add]

theorem Law.atom_bound (L : Law r N) (hr : 2 ≤ r) (i : Fin r) (j : Nat) :
    Q r N * L.bag.S (test (point j) i.val) ≤ L.bag.mass * P r N := by
  rw [L.atom]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt L.pos)
  have dim := dimensions r N hr
  have pos := Int.mul_pos (show 0 < (r:Int)-rem r N by omega)
    (show 0 < (width r N:Int)+1 by omega)
  have p := posP r N hr
  unfold P num at *
  split <;> first | exact Int.le_refl _ | split <;> omega

end Mix

end

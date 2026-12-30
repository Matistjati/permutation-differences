import ModularGame.Lower.Damage

/-!
# Oriented gap records and physical occupancy

Viewed along b, the sites before the hole carry a+b, those after the
hole carry a. Reversing the view exchanges the two counts. This lets
the same argument cover both possible displacements and both merge sides.
-/
open Finset ModularGame.Matching
noncomputable section
namespace ModularGame.Lower.Binary

structure Gap where
  l : ℕ
  r : ℕ
  deriving DecidableEq

namespace Gap

def w (g : Gap) := g.l+g.r+1
def rev (g : Gap) : Gap := ⟨g.r,g.l⟩
def view (g : Gap) (u : Bool) : Gap := if u then g.rev else g
def shift (g : Gap) (j : ℕ) : Gap := ⟨g.l+j,g.r-j⟩
def append (g : Gap) (k : ℕ) : Gap := ⟨g.l,g.r+k⟩

@[simp] theorem rev_rev (g : Gap) : g.rev.rev = g := rfl
@[simp] theorem view_view (g : Gap) (u : Bool) : (g.view u).view u = g := by
  cases u <;> rfl
@[simp] theorem view_false (g : Gap) : g.view false = g := rfl
@[simp] theorem view_true (g : Gap) : g.view true = g.rev := rfl
@[simp] theorem view_flip (g : Gap) (u : Bool) : g.view (!u) = (g.view u).rev := by
  cases u <;> rfl
@[simp] theorem w_rev (g : Gap) : g.rev.w = g.w := by simp [w,rev,add_comm]
@[simp] theorem w_view (g : Gap) (u : Bool) : (g.view u).w = g.w := by cases u <;> simp
@[simp] theorem w_shift (g : Gap) {j : ℕ} (hj : j ≤ g.r) : (g.shift j).w = g.w := by
  unfold w shift
  dsimp
  omega
@[simp] theorem w_append (g : Gap) (k : ℕ) : (g.append k).w = g.w+k := by simp [w,append]; omega

variable {n : ℕ}
def left (g : Gap) (a b p : ZMod n) := p + a - g.l • b
def right (g : Gap) (a b p : ZMod n) := p + a + (g.r+1) • b
theorem left_rev (g : Gap) (a b p : ZMod n) :
    g.rev.left (a+b) (-b) p = g.right a b p := by
  simp only [left,right,rev,smul_neg,add_smul,one_smul]
  abel
theorem right_rev (g : Gap) (a b p : ZMod n) :
    g.rev.right (a+b) (-b) p = g.left a b p := by
  simp only [left,right,rev,smul_neg,add_smul,one_smul]
  abel

theorem left_shift (g : Gap) (a b p : ZMod n) (j : ℕ) :
    (g.shift j).left a b (p+j • b) = g.left a b p := by
  simp only [left,shift,add_smul]
  abel

theorem right_shift (g : Gap) (a b p : ZMod n) {j : ℕ} (hj : j ≤ g.r) :
    (g.shift j).right a b (p+j • b) = g.right a b p := by
  have eq := congrArg (fun t : ℕ => t • b) (Nat.sub_add_cancel hj)
  simp only [add_smul] at eq
  simp only [right,shift,add_smul,one_smul,← eq]
  abel

theorem right_width (g : Gap) (a b p : ZMod n) :
    g.right a b p = g.left a b p + g.w • b := by
  simp only [right,left,w,add_smul,one_smul]
  abel
end Gap

variable {I : Type*} {n : ℕ} {M : Matching I (ZMod n)} {x : I → ZMod n}
    {s p t a b u : ZMod n} {i j k l : ℕ} {g f : Gap}

/-- Occupied run of k sources, positions 1 through k inclusive. -/
def Run (M : Matching I (ZMod n)) (x : I → ZMod n) (a b p : ZMod n) (k : ℕ) :=
  ∀ j : ℕ, 0 < j → j ≤ k → Has M x (p+j • b) a

structure Tile (M : Matching I (ZMod n)) (x : I → ZMod n) (a b p : ZMod n) (g : Gap) : Prop where
  hole : M.Free p
  before : Run M x (a+b) (-b) p g.l
  rest : Run M x a b p g.r
  left : Open M x (g.left a b p)
  right : Open M x (g.right a b p)

theorem Tile.rev (h : Tile M x a b p g) : Tile M x (a+b) (-b) p g.rev := by
  refine ⟨h.hole,?_,h.before,?_,?_⟩
  · simpa [Gap.rev] using h.rest
  · rw [Gap.left_rev]; exact h.right
  · rw [Gap.right_rev]; exact h.left

theorem tile_rev : Tile M x (a+b) (-b) p g.rev ↔ Tile M x a b p g :=
  ⟨fun h => by simpa using h.rev, Tile.rev⟩

theorem Run.zone (r : Run M x a b p k) (free : M.Free p) (le : j ≤ k) :
    Zone M p b (p+j • b) := by
  induction j with
  | zero => simpa using (Zone.start (b:=b) free)
  | succ j ih =>
    have h := (r (j+1) (by omega) le).busy
    rw [add_smul,one_smul,← add_assoc] at h ⊢
    exact .next (ih (by omega)) h

theorem Run.separate (r : Run M x a b p k) (free : M.Free p) (lt : i < j) (le : j ≤ k) :
    p + i • b ≠ p + j • b := by
  intro eq
  have h := r (j-i) (by omega) (by omega)
  have e : (j-i) • b + i • b = j • b := by rw [← add_smul,Nat.sub_add_cancel lt.le]
  have s : p + (j-i) • b = p := by
    apply add_right_cancel (b:=i • b)
    rw [add_assoc,e,eq]
  rw [s] at h
  exact h.busy free

/-- Two runs ending at the same external site must have the same initial hole. -/
theorem Run.same (r : Run M x a b p k) (free : M.Free p)
    (r' : Run M x a b t l) (free' : M.Free t)
    (eq : p+k • b=t+l • b) : p=t :=
  (r.zone free le_rfl).unique (eq.symm ▸ r'.zone free' le_rfl)

theorem Tile.left_unique (q : Tile M x a b p g) (r : Tile M x a b t f)
    (h : g.left a b p = f.left a b t) : p=t := by
  apply q.before.same q.hole r.before r.hole
  simp only [Gap.left] at h
  simp only [smul_neg]
  exact add_right_cancel (b:=a) (by convert h using 1 <;> abel)

theorem Tile.right_unique (q : Tile M x a b p g) (r : Tile M x a b t f)
    (h : g.right a b p = f.right a b t) : p=t := by
  apply q.rev.left_unique r.rev
  rwa [Gap.left_rev,Gap.left_rev]

/-- Shortened tiles temporarily keep both boundary addresses. -/
structure Inside (M : Matching I (ZMod n)) (x : I → ZMod n) (a b p : ZMod n) (g : Gap) : Prop where
  hole : M.Free p
  before : Run M x (a+b) (-b) p g.l
  rest : Run M x a b p g.r

theorem Tile.inside (h : Tile M x a b p g) : Inside M x a b p g := ⟨h.hole,h.before,h.rest⟩

theorem Inside.tile (h : Inside M x a b p g) (left : Open M x (g.left a b p))
    (right : Open M x (g.right a b p)) : Tile M x a b p g :=
  ⟨h.hole,h.before,h.rest,left,right⟩

/-- The filled gap from its first site to its last. -/
def Block (M : Matching I (ZMod n)) (x : I → ZMod n) (a b d : ZMod n) (k : ℕ) :=
  ∀ j : ℕ, j < k → Has M x (d - a + j • b) a

theorem Inside.glue (h : Inside M x a b p g) (fill : Block M x a b (g.right a b p) k) :
    Inside M x a b p (g.append k) := by
  refine ⟨h.hole,h.before,?_⟩
  intro j hj le
  by_cases short : j ≤ g.r
  · exact h.rest j hj short
  · have e : j=g.r+1+(j-(g.r+1)) := by omega
    have lt : j-(g.r+1)<k := by change j ≤ g.r+k at le; omega
    have row := fill _ lt
    convert row using 1
    have split : j • b = (g.r+1) • b + (j-(g.r+1)) • b := by rw [← add_smul,← e]
    rw [split,Gap.right]
    abel


/-- Sources in the initial part of a run after the reflected moves. -/
def Replaced (M : Matching I (ZMod n)) (x : I → ZMod n) (a b p : ZMod n) (k : ℕ) :=
  ∀ j : ℕ, j < k → Has M x (p+j • b) (a+b)

theorem survivor {k : ℕ} (le : k ≤ g.r) (free : M.Free (p+k • b))
    (old : Run M x (a+b) (-b) p g.l)
    (tail : ∀ j : ℕ, k < j → j ≤ g.r → Has M x (p+j • b) a)
    (rep : Replaced M x a b p k) :
    Inside M x a b (p+k • b) (g.shift k) := by
  refine ⟨free,?_,?_⟩
  · intro j pos bound
    change j ≤ g.l+k at bound
    by_cases h : j ≤ k
    · have eq : k • b = (k-j) • b + j • b := by rw [← add_smul,Nat.sub_add_cancel h]
      convert rep (k-j) (by omega) using 1
      rw [eq,smul_neg]
      abel
    · have eq : j • b = (j-k) • b + k • b := by rw [← add_smul,Nat.sub_add_cancel (by omega)]
      convert old (j-k) (by omega) (by omega) using 1
      rw [smul_neg,smul_neg,eq]
      abel
  · intro j pos bound
    change j ≤ g.r-k at bound
    rw [add_assoc,← add_smul]
    exact tail _ (by omega) (by omega)

/-- Filling to the left of the old hole, retaining its right run. -/
theorem fill (old : Run M x a b p g.r)
    (rep : Replaced M x (a+b) (-b) p (g.l+1)) :
    Block M x a b (g.left a b p) g.w := by
  intro j hj
  unfold Gap.w at hj
  by_cases h : j ≤ g.l
  · have eq : g.l • b = (g.l-j) • b + j • b := by rw [← add_smul,Nat.sub_add_cancel h]
    have row := rep (g.l-j) (by omega)
    rw [add_neg_cancel_right,smul_neg] at row
    convert row using 1
    rw [Gap.left,eq]
    abel
  · have eq : j • b = (j-g.l) • b + g.l • b := by rw [← add_smul,Nat.sub_add_cancel (by omega)]
    convert old (j-g.l) (by omega) (by omega) using 1
    rw [Gap.left,eq]
    abel

end ModularGame.Lower.Binary

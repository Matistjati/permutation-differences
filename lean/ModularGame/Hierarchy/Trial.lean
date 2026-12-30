import ModularGame.Hierarchy.Ticket
import ModularGame.Hierarchy.Canonical

/-!
# The finite distribution of a trial

A packet identifies a level, a trajectory start and a block
number. A missing packet accounts for unassigned visits.
Multiplicities are counts of target visits, so sampling packets
proportionally gives exactly the induced law of a uniform visit.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy

abbrev Packet (G : Type*) := Σ _ : ℕ, Node G
abbrev Coin (G : Type*) := ℕ × Option (Packet G)

structure Draw (G : Type*) where
  outcomes : Finset (Coin G)
  weight : Coin G → ℕ
  next : Coin G → State G
  cost : Coin G → ℕ

variable {G : Type*}

def Draw.den (q : Draw G) := ∑ a ∈ q.outcomes, q.weight a

def Draw.sum (q : Draw G) (c : Coin G → ℕ) := ∑ a ∈ q.outcomes, q.weight a * c a

def point (N : State G) (cost : ℕ) : Draw G :=
  ⟨{(0,none)},fun _ => 1,fun _ => N,fun _ => cost⟩

variable [Fintype G] [DecidableEq G] [AddCommGroup G]
  {M : State G} {D r L : ℕ} {g : G → ℕ}

def Draw.gain (q : Draw G) (M : State G) (g : G → ℕ) (a : Coin G) :=
  M.error g - (q.next a).error g

structure Plan (M : State G) (g : G → ℕ) (D r : ℕ) where
  x : ℕ → G
  k : ℕ
  trees : G → Tree
  update : Packet G → State G

namespace Plan

def W (p : Plan M g D r) := weights M.σ p.x D (M.active g r)

def row (p : Plan M g D r) := rows p.trees p.W p.k r

def packets (p : Plan M g D r) : Finset (Packet G) :=
  (range (p.k+2)).sigma (fun i => nodes (p.row i))

def batch (p : Plan M g D r) (a : Packet G) := block (p.row a.1) a.2

def visits (p : Plan M g D r) (a : Packet G) := weight (p.W a.2.1) (p.batch a)

def pile (p : Plan M g D r) := insert (none : Option (Packet G)) (p.packets.image some)

def mult (p : Plan M g D r) : Option (Packet G) → ℕ
  | none => ∑ s, missed (p.trees s) (p.W s) r
  | some a => p.visits a

def after (p : Plan M g D r) (L t : ℕ) : Option (Packet G) → State G
  | none => M
  | some a => if t < quota (Fintype.card G) L (M.error g) p.k a.1 then p.update a else M

def draw (p : Plan M g D r) (L : ℕ) : Draw G :=
  ⟨range (tickets (M.error g) p.k) ×ˢ p.pile,fun c => p.mult c.2,
    fun c => p.after L c.1 c.2,
    fun c => charge (Fintype.card G) L (M.error g) p.k c.1⟩

structure Valid (p : Plan M g D r) : Prop where
  size : D ≤ 2^p.k
  scale : 2^p.k ≤ 2*D
  supply : Deficit M g p.x D
  forest : Forest M.σ p.x D p.k p.trees
  consistent : ∀ s, p.trees s = canonical D (trajectory M.σ p.x D s) 0 p.k
  legal : ∀ a ∈ p.packets,
    Operation M (p.update a) (trajectory M.σ p.x D a.2.1) (p.batch a) ∧
    Improves M (p.update a) g r (p.visits a)

theorem prepare {x : ℕ → G} (dp : 0 < D) (sup : Deficit M g x D) (r : ℕ) :
    ∃ p : Plan M g D r, p.Valid := by
  let k := Nat.log 2 D + 1
  have size : D ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D).le
  have scale : 2^k ≤ 2*D := by
    rw [show k = _ from rfl,show 2^(Nat.log 2 D + 1) = 2*2^(Nat.log 2 D) from pow_succ' _ _]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ dp.ne')
  let trees (s : G) := canonical D (trajectory M.σ x D s) 0 k
  have f : Forest M.σ x D k trees := fun s => canonical_build (padded_trajectory M.σ x D s) 0 k
  let q : Plan M g D r := ⟨x,k,trees,fun _ => M⟩
  have each (a : Packet G) : ∃ N, a ∈ q.packets →
      Operation M N (trajectory M.σ x D a.2.1) (q.batch a) ∧
      Improves M N g r (q.visits a) := by
    by_cases mem : a ∈ q.packets
    · obtain ⟨hi,hj⟩ := mem_sigma.mp mem
      have valid := ((f a.2.1).legal size (mem_range.mp hi) (block_mem hj)).1
      obtain ⟨N,op,h⟩ := legal_update sup a.2.1 valid
      exact ⟨N,fun _ => ⟨op,h⟩⟩
    exact ⟨M,fun h => False.elim (mem h)⟩
  choose update good using each
  exact ⟨⟨x,k,trees,update⟩,size,scale,sup,f,fun _ => rfl,good⟩

variable {p : Plan M g D r}

theorem Valid.pile_sum (v : p.Valid) :
    ∑ a ∈ p.pile, p.mult a = D*(M.active g r).card := by
  rw [pile,sum_insert (by simp),sum_image (by exact Option.some_injective _ |>.injOn),
    packets,sum_sigma,add_comm]
  exact v.forest.distribution v.size (M.active g r) r

theorem Valid.den (v : p.Valid) (L : ℕ) :
    (p.draw L).den = tickets (M.error g) p.k * (D*(M.active g r).card) := by
  simp only [Draw.den,draw,sum_product,v.pile_sum,sum_const,card_range,smul_eq_mul]

theorem Valid.step (v : p.Valid) (L : ℕ) (c : Coin G) (mem : c ∈ (p.draw L).outcomes) :
    ∃ w, Improves M ((p.draw L).next c) g r w := by
  rcases c with ⟨t,_|a⟩
  · exact ⟨0,idle _ _ _⟩
  have inside : a ∈ p.packets := by
    simpa [pile] using (mem_product.mp mem).2
  simp only [draw,after]
  split
  · exact ⟨_,(v.legal a inside).2⟩
  exact ⟨0,idle _ _ _⟩

theorem Valid.cost (v : p.Valid) (L : ℕ) :
    (p.draw L).sum (p.draw L).cost * M.error g ≤
      2*(p.k+2)^2*Fintype.card G*L*(p.draw L).den := by
  rw [v.den]
  simp only [Draw.sum,draw,sum_product,← sum_mul,v.pile_sum,← mul_sum]
  have bound := Nat.mul_le_mul_left (D*(M.active g r).card)
    (charge_bound (M.error_bound g) p.k L)
  rw [mul_assoc]
  exact bound.trans (le_of_eq (by ring))

end Plan
end ModularGame.Hierarchy

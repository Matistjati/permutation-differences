import ModularGame.Bisection
import ModularGame.Potential

/-!
# Size of a batch selected by prefix bisection and a greedy scan
-/
open Finset
noncomputable section
namespace ModularGame

variable {I G : Type*} {m n k b d : ℕ}

theorem triples_lower {C : Finset I} {P : Finset G}
    (pc : P.card ≤ C.card) (two : 2 ≤ P.card) (half : k ≤ 2 * P.card) :
    k^3 ≤ 16 * (C ×ˢ P.offDiag).card := by
  have eq : P.offDiag.card = P.card * (P.card-1) := by
    rw [offDiag_card, Nat.mul_sub, mul_one]
  rw [card_product, eq]
  calc
    _ = k * (k*k) := by ring
    _ ≤ (2*C.card) * ((2*P.card) * (4*(P.card-1))) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul half (by omega))
    _ = _ := by ring

private theorem combine_counts {t v : ℕ} (pk : 0 < k)
    (many : k^3 ≤ 16 * t) (heavy : t ≤ 2^d * v) (degree : v ≤ 5*k*b)
    (narrow : m * 2^d ≤ 24*n*k) :
    k*m ≤ 1920*n*b := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k*k by positivity)
  calc
    _ = m * k^3 := by ring
    _ ≤ m * (16 * t) := Nat.mul_le_mul_left _ many
    _ ≤ m * (16 * (2^d * (5*k*b))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (heavy.trans (Nat.mul_le_mul_left _ degree)))
    _ = (m * 2^d) * (16 * (5*k*b)) := by ring
    _ ≤ (24*n*k) * (16 * (5*k*b)) := Nat.mul_le_mul_right _ narrow
    _ = _ := by ring

variable [AddCommGroup G] [Fintype G]

/-- A score in an interval of length 2^levels encodes the common reflection.
The interval stays fixed through all scans of a block. -/
structure Window (x : I → G) (m k : ℕ) where
  score : Triple I G → ℕ
  decode : ℕ → G
  start : ℕ
  levels : ℕ
  common : ∀ y, Common x (decode y) (fun a => score a = y)
  narrow : m * 2^levels ≤ 24 * Fintype.card G * k
  cheap : k * levels ≤ 5 * Fintype.card G

namespace Window
variable {x : I → G} (w : Window x m k) (C : Finset I) (P : Finset G)

def Fits := Inside (C ×ˢ P.offDiag) w.score w.start (2^w.levels)

def target := bisect (cumulative (C ×ˢ P.offDiag) w.score) w.start w.levels

def accept (a : Triple I G) := w.score a = w.target C P

def axis := w.decode (w.target C P)

theorem same : Common x (w.axis C P) (w.accept C P) := w.common _

variable {w C P}

theorem Fits.mono {C' : Finset I} {P' : Finset G} (fit : w.Fits C P)
    (hc : C' ⊆ C) (hp : P' ⊆ P) : w.Fits C' P' := by
  intro a ha
  obtain ⟨hi, hst⟩ := mem_product.mp ha
  exact fit a (mem_product.mpr ⟨hc hi, offDiag_mono hp hst⟩)

theorem Fits.heavy (fit : w.Fits C P) :
    (C ×ˢ P.offDiag).card ≤ 2^w.levels * (hits (w.accept C P) C P).card := by
  classical
  have e : hits (w.accept C P) C P =
      (C ×ˢ P.offDiag).filter (fun a => w.score a = w.target C P) := by
    ext a
    simp [hits, accept]
  rw [e]
  exact heavy_bound (C ×ˢ P.offDiag) w.score w.start w.levels fit

variable [DecidableEq I] [DecidableEq G] {B : Finset (Triple I G)}

theorem Fits.batch_lower (fit : w.Fits C P) (pk : 0 < k) (pc : P.card ≤ C.card)
    (ck : C.card ≤ k) (two : 2 ≤ P.card) (half : k ≤ 2 * P.card)
    (scan : Scan (w.accept C P) C P B) :
    k*m ≤ 1920 * Fintype.card G * B.card :=
  combine_counts pk (triples_lower pc two half) fit.heavy
    (scan.count (w.same C P) ck (pc.trans ck)) w.narrow

end Window

/-- Two independent windows of ordinary representatives give scores with
the required span for every cyclic order, including composite orders. -/
theorem cyclic_window {n : ℕ} [NeZero n] (x : I → ZMod n) (S : Finset I)
    (H : Finset (ZMod n)) (cs : S.card = m) (ch : H.card = m) (three : 3 ≤ m)
    (hk : k = blockSize n m) :
    ∃ C ⊆ S, ∃ P ⊆ H, C.card = k ∧ P.card = k ∧ ∃ w : Window x m k, w.Fits C P := by
  subst k
  have mn : m ≤ n := by
    have := card_le_univ H
    rwa [ch, ZMod.card] at this
  have pk : 0 < blockSize n m := lt_of_lt_of_le (by decide : 0 < 2) (size_two mn three)
  obtain ⟨C, hc, cc, a, ic⟩ :=
    window_exists S (fun i => (x i).val) (fun i _ => (x i).val_lt) cs size_le pk
  obtain ⟨P, hp, cp, b, ip⟩ :=
    window_exists H ZMod.val (fun i _ => i.val_lt) ch size_le pk
  obtain ⟨pw, wn, narrow⟩ := window_width mn size_le pk
  let z := windowWidth n m (blockSize n m)
  have pd := (pad pw).2
  have width : 2^depth z ≤ 6*n := pd.trans (Nat.mul_le_mul_left _ wn)
  have bound : m * 2^depth z ≤ 24 * n * blockSize n m := by
    calc
      _ ≤ m * (6*z) := Nat.mul_le_mul_left _ pd
      _ = 6 * (m*z) := by ring
      _ ≤ 6 * (4 * n * blockSize n m) := Nat.mul_le_mul_left _ narrow
      _ = _ := by ring
  exact ⟨C, hc, P, hp, cc, cp,
    ⟨scoreBy (fun i => (x i).val) ZMod.val, Nat.cast, a+b+b, depth z, zmod_common x,
      by rw [ZMod.card]; exact bound, by rw [ZMod.card]; exact size_depth (by omega) width⟩,
    score_span pw ic ip⟩

end ModularGame

import ModularGame.Outputs.Converge
import ModularGame.Outputs.Frequent
import ModularGame.Expected.Main

/-!
# Output laws for the fourth-root branch

In the light case the completing permutations can depend on the
entire terminal partial matching. Completion costs are already in
the allowance charged on the events where that matching is reached.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Outputs
open Support Reserve

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {x : I → G} {w L : ℕ} {a b : I ≃ G}
  {c : ℝ} {cost done : ℕ → ℝ} {E : Answers I G}

inductive Fourth (x : I → G) (L w : ℕ) :
    ℝ → (ℕ → ℝ) → (ℕ → ℝ) → Answers I G → Prop
  | frequent {P : Hierarchy.Profile G L} {d : G} {c : ℝ} {cost done : ℕ → ℝ}
      {E : Answers I G} (counts : P.f = freq univ x) (inside : d ∈ P.Y)
      (emits : Hierarchy.Emits P x w (Fintype.card G) (Hierarchy.start d) c cost done E) :
      Fourth x L w (↑(Fintype.card G*w:ℕ)+c) (fun t => ↑(Fintype.card G*w:ℕ)+cost t) done E
  | light {Z : Finset I} {c : ℝ} {cost done : ℕ → ℝ}
      {eval : (Matching I G → ℝ) → ℝ} {cut : (Matching I G → ℝ) → ℕ → ℝ}
      {finish : Matching I G → Pair I G}
      (many : Fintype.card G ≤ 2*Z.card) (cap : ∀ v, freq Z x v ≤ min (L^2) Z.card)
      (delivery : Delivery x Z w (min (L^2) Z.card) L (Expected.tail (Fintype.card G) L)
        (Matching.empty I G) c cost done eval cut)
      (complete : ∀ M, Partial.Route x Z w (min (L^2) Z.card) L
          (Expected.tail (Fintype.card G) L) (Matching.empty I G) M →
        ∃ z, Finished M x (finish M).1 (finish M).2 z ∧
          (z:ℝ) ≤ Expected.allowance (Fintype.card G) L) :
      Fourth x L w (c + Expected.allowance (Fintype.card G) L)
        (fun t => cost t + done t * Expected.allowance (Fintype.card G) L) done
        (fun t u => cut (fun M => u (finish M)) t)

theorem fourth (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (lp : 0 < L) (run : Expected.Run x L w a b c cost done) :
    ∃ E, Fourth x L w c cost done E := by
  classical
  cases run with
  | frequent counts inside proc _ =>
    obtain ⟨E,emits⟩ := proc.emits
    exact ⟨E,.frequent counts inside emits⟩
  | @light Z M a b _ c cost done many cap proc _ _ =>
    obtain ⟨eval,cut,delivery⟩ := deliver proc
    have choices (N : Matching I G)
        (route : Partial.Route x Z w (min (L^2) Z.card) L (Expected.tail (Fintype.card G) L)
          (Matching.empty I G) N) :
        ∃ z : Pair I G, ∃ k, Finished N x z.1 z.2 k ∧
          (k:ℝ) ≤ Expected.allowance (Fintype.card G) L := by
      obtain ⟨i,j,k,ok,price⟩ := Expected.light_finish size zero lp cap route
      exact ⟨(i,j),k,ok,price⟩
    let _ : Nonempty (Pair I G) := ⟨(a,b)⟩
    choose! finish valid using choices
    exact ⟨_,.light many cap delivery valid⟩

theorem Fourth.check (u : Fourth x L w c cost done E)
    (size : Fintype.card I = Fintype.card G) :
    Law (fun z => Expected.Run x L w z.1 z.2 c cost done) done E ∧ Grows E := by
  cases u with
  | frequent counts inside emits =>
    refine ⟨?_,emits.mono size⟩
    intro t
    obtain ⟨law,upper⟩ := emits.law size t
    refine ⟨law.weaken ?_,upper⟩
    rintro z ⟨k,route⟩
    exact .frequent counts inside emits.process route
  | @light Z c cost done eval cut finish many cap delivery complete =>
    constructor
    · intro t
      obtain ⟨law,upper⟩ := delivery.cut_law size cap t
      refine ⟨compose law (f:=fun M u => u (finish M)) ?_,upper⟩
      intro N route
      obtain ⟨z,solved,_⟩ := complete N route
      exact Moment.point (.light many cap delivery.process route solved)
    exact fun f nn => delivery.cut_mono size cap (fun M => nn (finish M))

end ModularGame.Outputs

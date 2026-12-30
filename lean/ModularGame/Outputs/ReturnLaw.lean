import ModularGame.Outputs.Calls
import ModularGame.Outputs.Return

/-!
# Continuation after solving the coset problems

The children emit pairs. Their product law is indexed below by
two tuples of permutations, in the order used by the assembly.
Each completed tuple gets its own continuation law. The expected
charge includes the continuation with exactly its probability of
being reached. It is bounded by the uniform numerical report.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Outputs
open Support Reserve

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {S : Finset G}
  {T w Λ L M F : ℕ} {h : Setup x S T w Λ L M F}
  {K : AddSubgroup G} [Fintype K]
  {d : Family h K} {kids : (G ⧸ K) → Report} {f : Family.Returns K → Report}
  {g : Family.Returns K → Answers I G}

def collect (a : (G ⧸ K) → Pair K K) : Family.Returns K :=
  (fun i => (a i).1,fun i => (a i).2)

def ReturnsLaw (d : Family h K) (f : Family.Returns K → Report)
    (g : Family.Returns K → Answers I G) :=
  ∀ z, d.allowed z → d.Answered z.1 z.2 (f z) (g z)

theorem return_exists (post : d.Post f) : ∃ g, ReturnsLaw d f g := by
  classical
  choose! g a using fun z hz => (post z hz).emits
  exact ⟨g,a⟩

theorem ReturnsLaw.post (later : ReturnsLaw d f g) : d.Post f :=
  fun z hz => (later z hz).returned

def familyPrice {J B : Type*} [Fintype J] (paid : J → ℕ → ℝ)
    (f : B → Report) (E : Kernel B) (t : ℕ) :=
  (∑ j, paid j t) + E t (fun z => (f z).cost t)

variable {P : (G ⧸ K) → Pair K K → Prop}
  {out : (G ⧸ K) → Answers K K} {paid : (G ⧸ K) → ℕ → ℝ}

def ReplyPath (d : Family h K) (P : (G ⧸ K) → Pair K K → Prop)
    (f : Family.Returns K → Report) (b : Pair I G) :=
  ∃ z, tuples P collect z ∧ d.allowed z ∧ d.Reply z.1 z.2 (f z) b.1 b.2

variable [Fintype (G ⧸ K)]

theorem ReturnsLaw.check (later : ReturnsLaw d f g)
    (runs : ∀ i, Records (P i) (kids i) (out i) (paid i))
    (ok : ∀ i z, P i z → ∀ u, d.z i u = z.1 u + z.2 u) :
    Records (ReplyPath d P f) (d.total kids) (thenDraw (together out collect) g)
      (familyPrice paid f (together out collect)) := by
  obtain ⟨⟨q,law,lo⟩,stable⟩ := together_law runs collect
  have allowed (z : Family.Returns K) (hz : tuples P collect z) : d.allowed z := by
    obtain ⟨a,ha,rfl⟩ := hz
    exact fun i => ok i _ (ha i)
  have both (t : ℕ) := later.post.dominates (m:=t)
    ((law t).1.weaken allowed) (law t).2 (lo t)
  have act (z : Family.Returns K) (hz : tuples P collect z) :
      Law (ReplyPath d P f) (f z).done (g z) := by
    have a := allowed z hz
    have localLaw : Law (fun b => d.Reply z.1 z.2 (f z) b.1 b.2) (f z).done (g z) :=
      (later z a).law
    exact localLaw.weaken _ (fun b path => ⟨z,hz,a,path⟩)
  refine ⟨⟨_,law.bind act,fun t => (both t).2⟩,?_,?_,?_⟩
  · intro u
    apply stable (fun t z => g z t u)
    intro z hz
    have grow : Grows (g z) := fun _ nn => (later z (allowed z hz)).mono nn
    exact grow.settles (act z hz) u
  · intro t
    have le : (∑ i, paid i t) ≤ ∑ i, (kids i).cost t :=
      sum_le_sum (fun i _ => (runs i).bounded t)
    exact (add_le_add le le_rfl).trans (both t).1
  · choose prices lim using fun i => (runs i).tends
    have ret (z : Family.Returns K) (hz : tuples P collect z) :
        ∃ c, Tendsto (f z).cost atTop (nhds c) :=
      ⟨_,(later z (allowed z hz)).returned.bound.1.1.1⟩
    obtain ⟨b,ends⟩ := stable (fun t z => (f z).cost t) ret
    exact ⟨_,(tendsto_finsetSum univ (fun i _ => lim i)).add ends⟩

end ModularGame.Outputs

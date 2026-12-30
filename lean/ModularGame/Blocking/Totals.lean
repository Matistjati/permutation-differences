import ModularGame.Blocking.Potential

/-!
# Flow volume and local charges

The sum of outgoing flows is k at either terminal and is exactly
the gate flow at each of the two vertices of every destination.
For an upper comparison flow, we only pay for arcs leaving gates
that the current flow uses, and for source arcs.
-/
open Finset
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {f g : Arc G → ℕ} {k r : ℕ}

def outgoing (f : Arc G → ℕ) (u : Vertex G) :=
  ∑ e, if tail e=u then f e else 0

def volume (f : Arc G → ℕ) : Vertex G → ℕ
  | .inl _ => f back
  | .inr (_,q) => f (gate q)

theorem volume_eq (h : N.Valid k f) (u : Vertex G) : outgoing f u = volume f u := by
  have eq : (∑ e, if head N.σ e=u then f e else 0) = outgoing f u := h.conserved u
  rcases u with ⟨_|_⟩|⟨_|_,q⟩
  · rw [← eq]
    simp [volume,head,Fintype.sum_sum_type,source,sink,back,minus,plus]
  · simp [volume,outgoing,tail,Fintype.sum_sum_type,source,sink,back,minus,plus]
  · simp [volume,outgoing,tail,Fintype.sum_sum_type,source,sink,gate,minus,plus]
  rw [← eq]
  simp [volume,head,Fintype.sum_sum_type,source,sink,gate,minus,plus]

theorem total_out (h : N.Valid k f) (z : Vertex G → ℤ) :
    (∑ e, (f e:ℤ)*z (tail e)) =
      (k:ℤ)*z source+k*z sink+
        ∑ q, (f (gate q):ℤ)*(z (minus q)+z (plus q)) := by
  rw [evaluate]
  change (∑ u, (outgoing f u:ℤ)*z u) = _
  have amount : f back = k := h.forced _ rfl
  simp only [volume_eq h,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
    volume,amount,source,sink,minus,plus,mul_add,sum_add_distrib]
  ring

theorem total_mass (h : Sound N k f) : (∑ e, f e) ≤ 2*k+2*k*N.C := by
  have eq := total_out h.valid (fun _ => 1)
  simp only [mul_one,← sum_mul,← Nat.cast_sum] at eq
  have le : (∑ e,f e) = k+k+(∑ q, f (gate q))*(1+1) := by exact_mod_cast eq
  linarith only [h.gate_total,le]

def toll (f : Arc G → ℕ) : Vertex G → ℤ
  | .inl false => 1
  | .inl true => 0
  | .inr (_,q) => if 0 < f (gate q) then 1 else 0

omit [Fintype G] [AddCommGroup G] [DecidableEq G] in
theorem toll_nonneg (f : Arc G → ℕ) (u : Vertex G) : 0 ≤ toll f u := by
  rcases u with ⟨_|_⟩|⟨b,q⟩ <;> simp only [toll] <;> try norm_num
  split <;> norm_num

theorem local_mass (h : Sound N k f) (ref : N.Valid r g) :
    (∑ e, (g e:ℤ)*toll f (tail e)) ≤ r+2*(k:ℤ)*N.C := by
  rw [total_out ref]
  have line (q : G) : (g (gate q):ℤ)*(toll f (minus q)+toll f (plus q)) =
      if q ∈ N.used f then (g (gate q):ℤ)*2 else 0 := by
    simp [Data.used,toll,minus,plus]
    split <;> ring
  simp only [line,sum_ite_mem,univ_inter]
  simp only [source,sink,toll,mul_one,mul_zero,add_zero]
  have cap : (∑ q ∈ N.used f, g (gate q)) ≤ k*N.C := by
    apply le_trans _ (Nat.mul_le_mul_right _ h.count)
    exact sum_le_card_nsmul _ _ _ (fun q _ => ref.bounded (gate q))
  rw [← sum_mul,← Nat.cast_sum]
  have := Nat.cast_le (α:=ℤ) |>.mpr cap
  push_cast at this ⊢
  linarith

end ModularGame.Blocking

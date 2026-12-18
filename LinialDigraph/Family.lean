module
prelude
public import LinialDigraph.Norm
public import LinialDigraph.Paths
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V : Type} {U : List V} {D : Arc V}
variable {P Q : Fam V} {p q : List V} {G : List V → Prop} {s k : Nat}
theorem together (h : pack U G P) (a : pack U G Q)
    (dis : ∀ x ∈ P.flatten, x ∉ Q.flatten) : pack U G (P++Q) := by
  refine ⟨?_,?_,?_⟩
  · rw [flatten_append]
    exact nodup_append.mpr ⟨h.1,a.1,by intro x hx y hy e;subst y;exact dis _ hx hy⟩
  · intro x hx;rw [flatten_append] at hx
    exact (mem_append.mp hx).elim (fun z => h.2.1 z) (fun z => a.2.1 z)
  · intro x hx;exact (mem_append.mp hx).elim (h.2.2 x) (a.2.2 x)
theorem uniq (h : P.flatten.Nodup) {p q : List V} (hp : p ∈ P) (hq : q ∈ P)
    {x} (hx : x ∈ p) (hy : x ∈ q) : p = q := by
  induction P with
  | nil => contradiction
  | cons a P ih =>
    obtain ⟨_,n,d⟩ := nodup_append.mp h
    rcases mem_cons.mp hp with rfl|u <;> rcases mem_cons.mp hq with rfl|v
    · rfl
    · exact (d _ hx _ (mem_flatten.mpr ⟨_,v,hy⟩) rfl).elim
    · exact (d _ hy _ (mem_flatten.mpr ⟨_,u,hx⟩) rfl).elim
    · exact ih n u v
theorem ndFam (h : P.flatten.Nodup) (e : ∀ p ∈ P, p ≠ []) : P.Nodup := by
  induction P with
  | nil => simp
  | cons a P ih =>
    obtain ⟨_,n,d⟩ := nodup_append.mp h
    obtain ⟨x,hx⟩ := exists_mem_of_ne_nil _ (e a (by simp))
    exact nodup_cons.mpr ⟨fun ha => d _ hx _ (mem_flatten.mpr ⟨_,ha,hx⟩) rfl,
      ih n (fun q hq => e _ (mem_cons_of_mem _ hq))⟩
theorem onePack (nd : p.Nodup) (ss : p ⊆ U) (g : G p) : pack U G [p] := by
  simpa [pack] using And.intro nd (And.intro ss g)
theorem appendMass (P Q : Fam V) : (P++Q).flatten.length = P.flatten.length + Q.flatten.length := by simp

theorem massLo (h : ∀ p ∈ P, s ≤ p.length) : s*P.length ≤ P.flatten.length := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [mem_cons,forall_eq_or_imp] at h
    have := ih h.2
    simp only [length_cons,flatten_cons,length_append,Nat.mul_succ];omega
theorem massHi (h : ∀ p ∈ P, p.length ≤ s) : P.flatten.length ≤ s*P.length := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [mem_cons,forall_eq_or_imp] at h
    have := ih h.2
    simp only [length_cons,flatten_cons,length_append,Nat.mul_succ];omega
theorem longFew (b : U.length < (k+1)*(s+1)) (h : pack U G P) :
    (large (s+1) P).length ≤ k := by
  have i : pack U G (large (s+1) P) := restrict h (sublist ..)
  have j : (s+1)*(large (s+1) P).length ≤ (large (s+1) P).flatten.length :=
    massLo fun _ hp => (msub.mp hp).2
  apply Nat.le_of_not_gt;intro g
  have z : (s+1)*(k+1) ≤ (s+1)*(large (s+1) P).length := Nat.mul_le_mul_left (s+1) g
  rw [Nat.mul_comm (k+1)] at b
  have := size i;omega
theorem saveSmall (b : U.length < (k+1)*(s+1)) (G : List V → Prop) :
    ∃ Q, pack U G Q ∧ Q.length ≤ k ∧ saving U G s + s*Q.length ≤ Q.flatten.length := by
  obtain ⟨P,h,e⟩ := (savSpec U G s).1
  let A := large (s+1) P
  let B := sub P (fun p => ¬ s+1 ≤ p.length)
  have pp : (A++B).Perm P := split .. 
  have a : A.flatten.length + B.flatten.length = P.flatten.length := by simpa using pp.flatten.length_eq
  have d : s*A.length + s*B.length = s*P.length := by
    rw [←Nat.left_distrib,←pp.length_eq,length_append]
  have u : B.flatten.length ≤ s*B.length := massHi (by
    intro p hp;have := (msub.mp hp).2;omega)
  have v : s*A.length ≤ A.flatten.length := massLo (by
    intro p hp;have := (msub.mp hp).2;omega)
  exact ⟨A,restrict h (sublist ..),longFew b h,by omega⟩
theorem trim (b : U.length < (k+1)*(s+1)) (h : pack U G P) (big : k ≤ P.length) :
    P.flatten.length + s*k ≤ cover U G k + s*P.length := by
  induction P using lenInd generalizing U with
  | ind P ih =>
    by_cases e : P.length = k
    · have := packDual h (Nat.le_of_eq e);rw [e];omega
    have ex : ∃ p ∈ P, p.length ≤ s := by
      apply Classical.byContradiction;intro no
      have le : (s+1)*P.length ≤ P.flatten.length := massLo (by
        intro p hp;apply Nat.lt_of_not_ge;intro le;exact no ⟨p,hp,le⟩)
      have := Nat.mul_le_mul_left (s+1) (by omega : k+1 ≤ P.length)
      have := size h;rw [Nat.mul_comm] at b;omega
    obtain ⟨p,hp,ps⟩ := ex
    obtain ⟨t,pt⟩ := pull hp
    have lt := pt.length_eq;rw [length_cons] at lt
    have v : pack U G (p::t) := ⟨pt.flatten.nodup h.1,fun _ hx => h.2.1 (pt.flatten.symm.subset hx),
      fun _ hx => h.2.2 _ (pt.symm.subset hx)⟩
    have w : pack U G t := restrict v (by exact .cons p (.refl _))
    have z := ih t (by omega) b w (by omega)
    have := pt.flatten.length_eq
    rw [flatten_cons,length_append] at this
    rw [lt,Nat.mul_succ];omega
end Linial

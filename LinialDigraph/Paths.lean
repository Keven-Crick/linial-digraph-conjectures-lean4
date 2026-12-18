module
prelude
public import LinialDigraph.Network
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V : Type} {U : List V} {D : Arc V}
@[elab_as_elim] theorem lenInd {motive : List V → Prop} (u : List V)
    (ind : ∀ l, (∀ t : List V, t.length < l.length → motive t) → motive l) : motive u := by
  suffices ∀ n, ∀ l : List V, l.length = n → motive l from this _ u rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih => intro l e; apply ind;intro t ht;exact ih _ (by omega : t.length < n) t rfl
theorem shift {u t : List V} (p : u.Perm t) (x : V) (j) :
    (slots (x::u) j).Perm (some x::slots t j) :=
  perm_middle.trans (((p.map some).append_left (replicate j none)).cons _)
theorem drain (s j : Nat) (M : Mat (Option V)) (r : Option V) (u : List V) (n : u.Nodup)
    (h : ∀ x ∈ u, r ≠ some x) (ok : allows (legal D) M)
    (row : (rows M).Perm (r::slots u j)) (col : (cols M).Perm (none::slots u j)) :
    ∃ p t N, (p++t).Perm u ∧ path D p ∧ (∀ x, r = some x → follows D x p) ∧
      feasible (legal D) (slots t j) N ∧
      cost (toll s) M = cost (toll s) N + (if r = none ∧ p ≠ [] then s else (0 : Nat)) := by
  induction u using lenInd generalizing M r with
  | ind u ih =>
    obtain ⟨⟨b,y⟩,hm,eq⟩ := mem_map.mp (row.symm.subset (mem_cons_self ..))
    change b = r at eq;subst b
    obtain ⟨B,hb⟩ := pull hm
    have rb := ((hb.map Prod.fst).symm.trans row).cons_inv
    have cb : (y::cols B).Perm (none::slots u j) := (hb.map Prod.snd).symm.trans col
    have okB : allows (legal D) B := fun a z e => ok _ _ (hb.symm.subset (mem_cons_of_mem _ e))
    have ec : cost (toll s) M = (toll s r y : Int) + cost (toll s) B := sumPerm hb _
    cases y with
    | none =>
      refine ⟨[],u,B,.refl _,trivial,fun _ _ => trivial,⟨rb,cb.cons_inv,okB⟩,?_⟩
      cases r <;> simp [ec,toll]
    | some y =>
      have hy : y ∈ u := by
        have t := cb.subset (mem_cons_self ..)
        simpa [slots,mem_replicate] using t
      obtain ⟨v,pv⟩ := pull hy
      have ny := nodup_cons.mp (pv.nodup n)
      have sm : (slots u j).Perm (some y::slots v j) :=
        ((pv.map some).append_left (replicate j none)).trans (shift (.refl _) y j)
      have c' := ((cb.trans (sm.cons none)).trans (Perm.swap _ _ _)).cons_inv
      obtain ⟨p,t,N,pt,pa,pf,good,ce⟩ := ih v (by have := pv.length_eq;simp at this;omega)
        B (some y) ny.2 (by intro x hx e;cases e;exact ny.1 hx) okB (rb.trans sm) c'
      refine ⟨y::p,t,N,(pt.cons y).trans pv.symm,⟨pf y rfl,pa⟩,?_,good,?_⟩
      · rintro x rfl
        exact (show x = y ∨ D x y from ok _ _ hm).resolve_left (fun e => h _ hy (congrArg some e))
      · have hne := h _ hy
        cases r with
        | none => simp [ec,toll,ce,Int.add_comm]
        | some x =>
          have ne : x ≠ y := by simpa using hne
          simp [ec,toll,ne,ce]

theorem allSelf {M : Mat (Option V)} (s : Nat)
    (o : feasible (legal D) (slots U 0) M) (f : V → Nat)
    (dec : ∀ x ∈ U, ∀ y ∈ U, D x y → f y < f x) :
    cost (toll s) M = U.length := by
  let g : Option V → Int := fun x => (x.map f |>.getD 0)
  have mon : ∀ p ∈ M, g p.2 ≤ g p.1 ∧ (g p.2 = g p.1 → toll s p.1 p.2 = 1) := by
    rintro ⟨a,b⟩ hp
    obtain ⟨x,hx,ex⟩ := mem_map.mp (show a ∈ U.map some from o.1.subset (mem_map.mpr ⟨_,hp,rfl⟩))
    obtain ⟨y,hy,ey⟩ := mem_map.mp (show b ∈ U.map some from o.2.1.subset (mem_map.mpr ⟨_,hp,rfl⟩))
    subst a;subst b
    rcases (show x = y ∨ D x y from o.2.2 _ _ hp) with e|e
    · subst x;simp [toll]
    · have := dec x hx y hy e
      simp [g];omega
  have eq : sumI M (fun p => g p.1) = sumI M (fun p => g p.2) := by
    simpa only [rows,cols,sumMap] using sumPerm (o.1.trans o.2.1.symm) g
  have l := o.1.length_eq
  simp [rows,slots] at l
  rw [← l]
  clear o l
  induction M with
  | nil => rfl
  | cons a M ih =>
    simp only [mem_cons,forall_eq_or_imp] at mon
    have le : sumI M (fun p => g p.2) ≤ sumI M (fun p => g p.1) := sumMono fun p hp => (mon.2 p hp).1
    simp only [sumCons] at eq
    have e := mon.1.1
    have ca := mon.1.2 (by omega)
    have hb := ih mon.2 (by omega)
    unfold cost at *
    simp only [sumCons,length_cons,ca];omega

theorem unpack {M : Mat (Option V)} {j : Nat} (s : Nat) (n : U.Nodup)
    (o : feasible (legal D) (slots U j) M) (f : V → Nat)
    (dec : ∀ x ∈ U, ∀ y ∈ U, D x y → f y < f x) :
    ∃ P, pack U (path D) P ∧ P.length ≤ j ∧
      cost (toll s) M + P.flatten.length = (U.length : Int) + ↑(s*P.length) := by
  induction j generalizing M U with
  | zero => exact ⟨[],nilPack,Nat.le_refl _,by simp [allSelf s o f dec]⟩
  | succ j ih =>
    obtain ⟨p,t,N,pt,pa,_,good,ce⟩ := drain s j M none U n (by simp) o.2.2 o.1 o.2.1
    have nt := nodup_append.mp (pt.symm.nodup n)
    have ts : t ⊆ U := fun _ hx => pt.subset (mem_append_right _ hx)
    obtain ⟨Q,hq,hl,eq⟩ := ih nt.2.1 good (by intro x hx y hy;exact dec _ (ts hx) _ (ts hy))
    have len := pt.length_eq
    rw [length_append] at len
    by_cases hp : p = []
    · refine ⟨Q,⟨hq.1,fun _ hx => ts (hq.2.1 hx),hq.2.2⟩,by omega,?_⟩
      simp [hp] at ce len;omega
    · refine ⟨p::Q,⟨?_,?_,?_⟩,by simp;omega,?_⟩
      · exact nodup_append.mpr ⟨nt.1,hq.1,fun a ha b hb => nt.2.2 a ha b (hq.2.1 hb)⟩
      · intro a ha
        rcases mem_append.mp (show a ∈ p++Q.flatten from ha) with e|e
        · exact pt.subset (mem_append_left _ e)
        · exact ts (hq.2.1 e)
      · simp only [mem_cons,forall_eq_or_imp];exact ⟨pa,hq.2.2⟩
      · simp [hp] at ce
        simp only [flatten_cons,length_append,length_cons,Nat.mul_succ];omega
end Linial

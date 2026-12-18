module
prelude
public import LinialDigraph.Basic
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V : Type}
abbrev Mat (V : Type) := List (V × V)
abbrev rows (M : Mat V) := M.map Prod.fst
abbrev cols (M : Mat V) := M.map Prod.snd
def sumI (l : List V) (f : V → Int) := (l.map f).sum
@[simp] theorem sumNil (f : V → Int) : sumI [] f = 0 := rfl
@[simp] theorem sumCons (x : V) (l : List V) (f : V → Int) :
    sumI (x::l) f = f x + sumI l f := rfl
theorem sumPerm {l t : List V} (p : l.Perm t) (f : V → Int) : sumI l f = sumI t f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [sumCons,ih]
  | swap => simp only [sumCons];omega
  | trans _ _ h g => exact h.trans g
theorem sumAppend (l t : List V) (f : V → Int) : sumI (l++t) f = sumI l f + sumI t f := by
  induction l <;> simp_all [Int.add_assoc]
theorem sumMap {W : Type} (l : List V) (g : V → W) (f : W → Int) :
    sumI (l.map g) f = sumI l (fun x => f (g x)) := by simp [sumI, Function.comp_def]
theorem sumSub (l : List V) (f g : V → Int) :
    sumI l (fun x => f x - g x) = sumI l f - sumI l g := by
  induction l <;> simp_all only [sumCons,sumNil] <;> omega
theorem sumMono {l : List V} {f g : V → Int} (h : ∀ x ∈ l, f x ≤ g x) :
    sumI l f ≤ sumI l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih =>
    simp only [mem_cons,forall_eq_or_imp] at h
    exact Int.add_le_add h.1 (ih h.2)
theorem sumEq {l : List V} {f g : V → Int} (h : ∀ x ∈ l, f x = g x) :
    sumI l f = sumI l g := by unfold sumI;rw [map_inj_left.mpr h]
theorem pull {x : V} {l : List V} (h : x ∈ l) : ∃ t, l.Perm (x::t) := by
  obtain ⟨a,b,rfl⟩ := mem_iff_append.mp h
  exact ⟨a++b,perm_middle⟩
theorem minInt {A : Type} (p : A → Prop) (f : A → Int) (ex : ∃ a, p a)
    (m : Int) (lb : ∀ a, p a → m ≤ f a) :
    ∃ a, p a ∧ ∀ b, p b → f a ≤ f b := by
  obtain ⟨a,h,g⟩ := least p (fun a => (f a - m).toNat) ex
  exact ⟨a,h,fun b hb => by have := g b hb;have hh := lb b hb;omega⟩

section
variable {E : Arc V} {c : V → V → Nat} {M : Mat V}
def cost (c : V → V → Nat) (M : Mat V) := sumI M fun t => c t.1 t.2
theorem costNN (c : V → V → Nat) (B : Mat V) : 0 ≤ cost c B := by
  unfold cost;induction B <;> simp only [sumNil,sumCons] <;> omega
def allows (E : Arc V) (M : Mat V) := ∀ a b, (a,b) ∈ M → E a b
def feasible (E : Arc V) (U : List V) (M : Mat V) := (rows M).Perm U ∧ (cols M).Perm U ∧ allows E M
def cheapest (E : Arc V) (c : V → V → Nat) (U : List V) (M : Mat V) :=
  feasible E U M ∧ ∀ N, feasible E U N → cost c M ≤ cost c N
theorem optimum (E : Arc V) (c : V → V → Nat) (U : List V) (re : ∀ x, E x x) :
    ∃ M, cheapest E c U M := by
  apply minInt (feasible E U) (cost c) _ 0
  · intro l _
    exact costNN c l
  · refine ⟨U.map (fun x => (x,x)), ?_,?_,?_⟩
    · simp [rows,Function.comp_def]
    · simp [cols,Function.comp_def]
    · intro a b h;obtain ⟨x,_,e⟩ := mem_map.mp h;cases e;apply re

inductive Route (E : Arc V) (c : V → V → Nat) (M : Mat V) : V → V → List V → Int → Prop where
  | stop (x : V) : Route E c M x x [] 0
  | step {r x y z l w} : (r,x) ∈ M → E r y → Route E c M y z l w →
    Route E c M x z (x::l) ((c r y : Int) - c r x + w)
variable {x y z : V} {l : List V} {w : Int}
theorem routeMove (h : Route E c M x y l w) (nd : l.Nodup)
    (N : Mat V) (avail : ∀ a b, (a,b) ∈ M → b ∈ l → (a,b) ∈ N) (ok : allows E N) :
    ∃ B, allows E B ∧ (rows B).Perm (rows N) ∧
      (x::cols B).Perm (y::cols N) ∧ cost c B = cost c N + w := by
  induction h generalizing N with
  | stop => exact ⟨N,ok,.refl _,.refl _,by omega⟩
  | @step r x y z l w hx hy _ ih =>
    obtain ⟨nn,nl⟩ := nodup_cons.mp nd
    obtain ⟨T,pt⟩ := pull (avail r x hx (by simp))
    obtain ⟨B,bo,br,bc,bw⟩ := ih nl T (by
      intro a b h hb
      rcases mem_cons.mp (pt.subset (avail a b h (mem_cons_of_mem _ hb))) with e|f
      · cases e; contradiction
      · exact f) (fun a b h => ok a b (pt.symm.subset (mem_cons_of_mem _ h)))
    refine ⟨(r,y)::B,?_, (br.cons r).trans (pt.map Prod.fst).symm, ?_, ?_⟩
    · intro a b h
      rcases mem_cons.mp h with e|f
      · cases e;exact hy
      · exact bo a b f
    · exact (bc.cons x).trans ((Perm.swap _ _ _).trans ((pt.map Prod.snd).symm.cons z))
    · have h : cost c N = (c r x : Int) + cost c T := sumPerm pt _
      change (c r y : Int) + cost c B = _
      omega

theorem extendR {r : V} (h : Route E c M x y l w) (hr : (r,y) ∈ M) (e : E r z) :
    Route E c M x z (l++[y]) (w + ((c r z : Int)-c r y)) := by
  induction h with
  | stop => simpa using Route.step hr e (Route.stop (E:=E) (c:=c) (M:=M) z)
  | step a b _ ih => rw [cons_append,Int.add_assoc];exact .step a b (ih hr)
def simple (E : Arc V) (c : V → V → Nat) (M : Mat V) (y : V) (w : Int) :=
  ∃ x l, Route E c M x y l w ∧ l.Nodup
theorem routeMin (E : Arc V) (c : V → V → Nat) (M : Mat V) (y : V) :
    ∃ w, simple E c M y w ∧ ∀ v, simple E c M y v → w ≤ v := by
  apply minInt (simple E c M y) id ⟨0,y,[],.stop _,by simp⟩ (-cost c M)
  rintro w ⟨x,l,h,n⟩
  have aux : ∀ N : Mat V, (∀ a b, (a,b) ∈ M → b ∈ l → (a,b) ∈ N) → -cost c N ≤ w := by
    intro N av
    obtain ⟨B,_,_,_,bw⟩ := routeMove (E:=fun _ _ => True) (c:=c)
      (M:=M) (x:=x) (y:=y) (l:=l) (w:=w)
      (by clear av n;induction h with
          | stop => exact .stop _
          | step hr _ _ ih => exact .step hr trivial ih) n N av (by intro _ _ _;trivial)
    have pos := costNN c B
    omega
  exact aux M (by intro _ _ a _;exact a)

theorem noCycle {U : List V} (opt : cheapest E c U M)
    (h : Route E c M y y l w) (nd : l.Nodup) : 0 ≤ w := by
  obtain ⟨B,bo,br,bc,bw⟩ := routeMove h nd M (fun _ _ a _ => a) opt.1.2.2
  have := opt.2 B ⟨br.trans opt.1.1,bc.cons_inv.trans opt.1.2.1,bo⟩
  omega
theorem trimRoute {U : List V} (o : cheapest E c U M) (h : Route E c M x y l w)
    (n : l.Nodup) : ∃ t v, Route E c M x y t v ∧ t.Nodup ∧ y ∉ t ∧ v ≤ w ∧ t ⊆ l := by
  induction h with
  | stop x => exact ⟨[],0,.stop _, by simp⟩
  | @step r x y z l w h e hr ih =>
    by_cases eq : x = z
    · subst z
      exact ⟨[],0,.stop _,by simp [noCycle o (.step h e hr) n]⟩
    · obtain ⟨t,v,ht,nt,hz,le,st⟩ := ih (nodup_cons.mp n).2
      refine ⟨x::t,_,.step h e ht, nodup_cons.mpr ⟨fun a => (nodup_cons.mp n).1 (st a),nt⟩, ?_, by omega,cons_subset_cons _ st⟩
      simp [hz,Ne.symm eq]

theorem prices {U : List V} (o : cheapest E c U M) :
    ∃ p : V → Int, ∀ r x, (r,x) ∈ M → ∀ y, E r y → p y - c r y ≤ p x - c r x := by
  let p := fun y => (routeMin E c M y).choose
  have hp (y) : simple E c M y (p y) ∧ ∀ v, simple E c M y v → p y ≤ v :=
    (routeMin E c M y).choose_spec
  refine ⟨p,fun r x hx y he => ?_⟩
  obtain ⟨a,l,h,n⟩ := (hp x).1
  obtain ⟨t,v,ht,nt,hz,le,st⟩ := trimRoute o h n
  have q := (hp y).2 _ ⟨a,_,extendR ht hx he, nodup_append.mpr ⟨nt,by simp, by
    intro i hi j hj; simp only [mem_singleton] at hj;subst j;intro eq;subst i; contradiction⟩⟩
  omega
end
end Linial

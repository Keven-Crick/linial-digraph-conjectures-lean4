module
prelude
public import LinialDigraph.Sharp
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V : Type} {U : List V} {D : Arc V}

/- Additional results on DAGs. The assignment proof of the main result
   needs neither the concavity statement nor the exact stable-cut minimum. -/
theorem sinkOrder {U : List V} (ac : acyclic D U) : ∃ f : V → Nat, ∀ x ∈ U, ∀ y ∈ U, D x y → f y < f x := by
    by_cases e : U = []
    · subst U;exact ⟨fun _ => 0,by simp⟩
    obtain ⟨z,hz,zz⟩ := ac U (by simp) e
    let T := sub U (fun x => x ≠ z)
    have lt : T.length < U.length := by
      have := splitLen U (fun x => x ≠ z)
      have h : z ∈ sub U (fun x => ¬ x ≠ z) := msub.mpr ⟨hz,by simp⟩
      have := length_pos_of_mem h
      unfold T;omega
    obtain ⟨f,dec⟩ := sinkOrder (U:=T) (fun s hs => ac s (fun _ ex => (msub.mp (hs ex)).1))
    refine ⟨fun x => if x = z then 0 else f x + 1,?_⟩
    intro x hx y hy arc
    have ne : x ≠ z := by intro eq;subst x;exact zz _ hy arc
    by_cases u : y = z
    · simp [u,ne]
    · simpa [ne,u] using dec x (msub.mpr ⟨hx,ne⟩) y (msub.mpr ⟨hy,u⟩) arc

termination_by U.length
decreasing_by exact lt

variable {a b : V → Int} {m : Nat}
theorem telescopePath (h : Labels U D m a b) (x : V) (p : List V)
    (subp : x::p ⊆ U) (g : path D (x::p)) : sumI (x::p) (dist a b) ≤ a x := by
  have hx := subp (mem_cons_self ..)
  induction p generalizing x with
  | nil => simp only [sumCons,sumNil,dist];have := h.low _ hx;omega
  | cons y p ih =>
    have hy : y ∈ U := subp (by simp)
    have edge := h.edge _ hx _ hy g.1
    have r := ih y (fun _ e => subp (mem_cons_of_mem _ e)) g.2 hy
    rw [sumCons];unfold dist at *;omega

theorem pathPrices (h : Labels U D m a b) {P : Fam V} (g : pack U (path D) P) :
    sumI P.flatten (dist a b) ≤ ↑(m * P.length) := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have r := ih (restrict g (List.sublist_cons_self ..))
    obtain ⟨_,sp,gp⟩ := piece g (mem_cons_self ..)
    have l : sumI p (dist a b) ≤ m := by
      cases p with
      | nil => simp
      | cons x p => exact Int.le_trans (telescopePath h x p sp gp) (h.up x (sp (mem_cons_self ..)))
    rw [flatten_cons,sumAppend,length_cons,Nat.mul_succ];omega

theorem vertexPrices (h : Labels U D m a b) {t : List V} (st : t ⊆ U) :
    sumI t (dist a b) ≤ t.length := by
  induction t with
  | nil => simp
  | cons x t ih =>
    have r := ih (fun _ e => st (mem_cons_of_mem _ e))
    have d := h.diff x (st (mem_cons_self ..))
    rw [sumCons,length_cons];unfold dist at *;omega

theorem weakPrices (n : U.Nodup) (h : Labels U D m a b) {P} (g : pack U (path D) P) :
    sumI U (dist a b) + P.flatten.length ≤ (U.length : Int) + ↑(m*P.length) := by
  let T := sub U (fun x => x ∉ P.flatten)
  have nd : (P.flatten++T).Nodup := nodup_append.mpr ⟨g.1,n.sublist (sublist ..),by
    intro x hx y hy e;subst y;exact (msub.mp hy).2 hx⟩
  have pm : (P.flatten++T).Perm U := by
    apply (perm_ext_iff_of_nodup nd n).mpr
    intro x
    rw [mem_append,msub]
    have hx : x ∈ P.flatten → x ∈ U := fun z => g.2.1 z
    grind
  have eq := pm.length_eq
  rw [length_append] at eq
  rw [← sumPerm pm,sumAppend]
  have := pathPrices h g
  have := vertexPrices h (t:=T) (fun _ e => (msub.mp e).1)
  omega

theorem supportingPrice (n : U.Nodup) (l : loopless D) (ac : acyclic D U) {k : Nat} (hk : 0 < k) :
    ∃ d : Nat, ∀ j, lam U D j + d*k ≤ lam U D k + d*j := by
  obtain ⟨f,dec⟩ := sinkOrder ac
  obtain ⟨M,mo⟩ := optimum (legal D) (toll 0) (slots U k)
    (by intro x;cases x with | none => trivial | some x => exact .inl rfl)
  obtain ⟨d,a,b,_,h,eq⟩ := labelExists l hk mo
  obtain ⟨Q,hq,lq,cq⟩ := unpack 0 n mo.1 f dec
  simp only [Nat.zero_add,Nat.zero_mul,Int.natCast_zero,Int.add_zero] at h cq
  rw [← Int.natCast_mul,Nat.mul_comm] at eq
  have := packDual hq lq
  refine ⟨d,?_⟩
  intro j
  obtain ⟨P,hp,lp,ep⟩ := (covSpec U (path D) j).1
  have := weakPrices n h hp
  have := Nat.mul_le_mul_left d lp
  unfold lam;omega

theorem lambda_concavity (n : U.Nodup) (l : loopless D) (ac : acyclic D U) (i : Nat) :
    lam U D i ≤ lam U D (i+1) ∧ lam U D i + lam U D (i+2) ≤ 2 * lam U D (i+1) := by
  obtain ⟨d,p⟩ := supportingPrice n l ac (Nat.succ_pos i)
  have a := p i
  have b := p (i+2)
  simp only [Nat.mul_succ] at a b
  obtain ⟨P,hp,lp,ep⟩ := (covSpec U (path D) i).1
  have le : lam U D i ≤ lam U D (i+1) := Nat.le_trans (Nat.le_of_eq ep.symm) (packDual hp (Nat.le.step lp))
  have m : i.succ = i + 1 := rfl
  rw [m] at a b
  exact ⟨le,by omega⟩

theorem priceCeiling (n : U.Nodup) (h : Labels U D m a b) :
    sumI U (dist a b) ≤ pi U D m := by
  obtain ⟨P,hp,ep⟩ := (savSpec U (path D) m).1
  have := weakPrices n h hp
  have := vertexPrices h (t:=U) (by simp)
  unfold pi;omega

theorem pricesExact (n : U.Nodup) (l : loopless D) (ac : acyclic D U) (s : Nat) :
    ∃ a b, Labels U D s a b ∧ sumI U (dist a b) = pi U D s := by
  obtain ⟨f,dec⟩ := sinkOrder ac
  obtain ⟨M,mo⟩ := optimum (legal D) (toll s) (slots U (U.length+1))
    (by intro x;cases x with | none => trivial | some x => exact .inl rfl)
  obtain ⟨d,a,b,hz,h,eq⟩ := labelExists l (Nat.succ_pos _) mo
  have := hz (by omega)
  subst d
  obtain ⟨Q,hq,_,cq⟩ := unpack s n mo.1 f dec
  simp only [Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.add_zero] at h eq
  have := packSave hq s
  have := priceCeiling n h
  have := (savSpec U (path D) s).2.1
  refine ⟨_,_,h,?_⟩
  unfold pi at *;omega

theorem crosses (h : Labels U D m a b) (i : Nat) (x y : V) (hx : x ∈ U) (hy : y ∈ U)
    (hx' : b x ≤ i) (hy' : (i : Int) < a y) (p : List V) (hp : p ⊆ U)
    (g : path D (x :: (p ++ [y]))) : meets p (sub U (debit a b i)) := by
  induction p generalizing x with
  | nil => have := h.edge x hx y hy g.1;omega
  | cons z p ih =>
    have hz := hp (mem_cons_self ..)
    have le := h.edge x hx z hz g.1
    by_cases mid : (i : Int) < b z
    · exact ⟨z,by simp,msub.mpr ⟨hz,by omega,mid⟩⟩
    · obtain ⟨w,hw,wt⟩ := ih z hz (by omega) (fun _ e => hp (mem_cons_of_mem _ e)) g.2
      exact ⟨w,mem_cons_of_mem _ hw,wt⟩

def clampTo (m : Nat) (a : V → Int) := fun x => min (m : Int) (max 0 (a x))
theorem clamped (h : Labels U D m a b) : Labels U D m (clampTo m a) (clampTo m b) := by
  constructor
  · intro x _;unfold clampTo;omega
  · intro x _;unfold clampTo;omega
  · intro x hx;have := h.diff x hx;unfold clampTo;omega
  · intro x hx y hy e;have := h.edge x hx y hy e;unfold clampTo;omega

/-- Lemma 2.6(c). The path condition holds even for non-simple walks. -/
theorem stable_cut_exact (n : U.Nodup) (l : loopless D) (ac : acyclic D U) (s : Nat) :
    ∃ X T : Nat → List V, (∀ i < s, cutPair U D (X i) (T i)) ∧
      (∀ i j, i ≠ j → ∀ x ∈ X i, x ∉ X j) ∧
      sumI (range s) (fun i => ((X i).length : Int) - (T i).length) = pi U D s := by
  obtain ⟨a,b,h,eq⟩ := pricesExact n l ac s
  refine ⟨fun i => sub U (selected a b i),fun i => sub U (debit a b i),?_,?_,?_⟩
  · intro i _
    refine ⟨n.sublist (sublist ..),n.sublist (sublist ..),(sublist ..).subset,(sublist ..).subset,?_,?_⟩
    · intro x hx ht
      exact Int.not_lt.mpr (msub.mp ht).2.1 (msub.mp hx).2.2
    · intro x hx y hy
      exact crosses h i x y (msub.mp hx).1 (msub.mp hy).1 (msub.mp hx).2.1 (msub.mp hy).2.2
  · intro i j ne x hi hj
    have := h.diff x (msub.mp hi).1
    obtain ⟨_,li,ri⟩ := msub.mp hi
    obtain ⟨_,lj,rj⟩ := msub.mp hj
    omega
  · let w := fun x i => bit i (a x) - bit i (b x)
    have e : sumI U (fun x => sumI (range s) (w x)) = sumI U (dist (clampTo s a) (clampTo s b)) := by
      apply sumEq
      intro x _
      unfold w dist clampTo;rw [sumSub,bits,bits]
    have ge : sumI U (dist a b) ≤ sumI U (dist (clampTo s a) (clampTo s b)) := by
      apply sumMono;intro x hx
      have := h.up x hx;have := h.low x hx
      unfold dist clampTo;omega
    have le := priceCeiling n (clamped h)
    rw [exchange U (range s) w] at e
    exact Eq.trans (sumEq (fun i _ => (stepCount U a b i).symm)) (by change sumI (range s) (fun i => sumI U (fun x => w x i)) = _;omega)

def excess (U : List V) (D : Arc V) (s i : Nat) :=
  ((range i).map fun j => lam U D (j+1) - lam U D j - s).sum

theorem excessStep (U : List V) (D : Arc V) (s i : Nat) :
    excess U D s (i+1) = excess U D s i + (lam U D (i+1) - lam U D i - s) := by
  simp [excess,range_succ]

/-- Lemma 2.6(b), with the sum stopped at the vertex count. -/
theorem conjugate_partitions (n : U.Nodup) (l : loopless D) (ac : acyclic D U) (s : Nat) :
    U.length - pi U D s = excess U D s U.length := by
  have zero : lam U D 0 = 0 := by
    obtain ⟨P,_,lp,e⟩ := (covSpec U (path D) 0).1
    have : P = [] := eq_nil_of_length_eq_zero (by omega)
    subst P;exact e.symm
  have max (i : Nat) : (∀ j ≤ i, lam U D j ≤ excess U D s i + s*j) ∧
      (∃ j, excess U D s i + s*j = lam U D j) ∧
      (lam U D i + s ≤ lam U D (i+1) → excess U D s i + s*i = lam U D i) := by
    induction i with
    | zero =>
      have e : excess U D s 0 = 0 := rfl
      refine ⟨?_,⟨0,by simp [e,zero]⟩,by simp [e,zero]⟩
      intro j hj;have : j = 0 := by omega
      simp [this,zero]
    | succ i ih =>
      have c := (lambda_concavity n l ac i).2
      have v (r : lam U D i + s ≤ lam U D (i+1)) :
          excess U D s (i+1) + s*(i+1) = lam U D (i+1) := by
        rw [excessStep,Nat.mul_succ];have := ih.2.2 r;omega
      refine ⟨?_,?_,fun e => v (by change lam U D (i+1) + s ≤ lam U D (i+2) at e;omega)⟩
      · intro j hj
        rw [excessStep]
        by_cases e : j = i+1
        · rw [e,Nat.mul_succ];have := ih.1 i (by omega);omega
        · have := ih.1 j (by omega);omega
      · by_cases e : lam U D i + s ≤ lam U D (i+1)
        · exact ⟨i+1,v e⟩
        · obtain ⟨j,hj⟩ := ih.2.1
          exact ⟨j,by rw [excessStep];omega⟩
  obtain ⟨bd,⟨j,hj⟩,_⟩ := max U.length
  obtain ⟨Q,hq,lq,eq⟩ := saveSmall (U:=U) (s:=s) (k:=U.length)
    (by rw [Nat.mul_succ];omega) (path D)
  have lo : Q.flatten.length ≤ lam U D Q.length := packDual hq (Nat.le_refl _)
  have := bd _ lq
  obtain ⟨P,hp,lp,ep⟩ := (covSpec U (path D) j).1
  have := packSave hp s
  have := Nat.mul_le_mul_left s lp
  have := (savSpec U (path D) s).2.1
  unfold lam at hj
  unfold pi;omega
end Linial

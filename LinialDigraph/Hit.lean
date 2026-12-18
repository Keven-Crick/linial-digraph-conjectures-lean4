module
prelude
public import LinialDigraph.Gadgets
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V : Type} {U : List V} {D : Arc V}
variable {P Q : Fam V} {x : List V} {s k : Nat}
def touch (P : Fam V) (x : List V) := sub P (meets x)
theorem touchLen (P : Fam V) (x : List V) : (touch P x).length = hits P x := rfl
theorem hitsAll : hits P x = P.length ↔ ∀ p ∈ P, meets x p := by
  constructor
  · intro eq p hp
    apply Classical.byContradiction;intro no
    have len := splitLen P (meets x)
    have h : p ∈ sub P (fun a => ¬meets x a) := msub.mpr ⟨hp,no⟩
    have e : (sub P (fun a => ¬meets x a)).length = 0 := by
      change (sub P (meets x)).length = P.length at eq;omega
    rw [length_eq_zero_iff.mp e] at h;contradiction
  · intro h;unfold hits;rw [filter_eq_self.mpr (by simpa using h)]
theorem upperHits (n : P.flatten.Nodup) (x : List V) :
    hits P x ≤ (sub x (fun y => y ∈ P.flatten)).length := by
  have st : (touch P x).Sublist P := sublist ..
  have nd := ndFam (n.sublist (flatSub st)) (by
    intro p hp e;obtain ⟨v,_,hv⟩ := (msub.mp hp).2;rw [e] at hv;contradiction)
  apply injectBound nd (fun p v => v ∈ p)
  · intro p h
    obtain ⟨v,hx,hv⟩ := (msub.mp h).2
    exact ⟨v,msub.mpr ⟨hx,mem_flatten.mpr ⟨_,st.subset h,hv⟩⟩,hv⟩
  · exact fun _ ha _ hb _ _ hx hy => uniq n (st.subset ha) (st.subset hb) hx hy
theorem hitBound (n : P.flatten.Nodup) (x : List V) : hits P x ≤ x.length :=
  Nat.le_trans (upperHits n x) (sublist ..).length_le
theorem allOfHits (n : P.flatten.Nodup) (e : hits P x = x.length) : x ⊆ P.flatten := by
  intro v hv
  apply Classical.byContradiction;intro no
  have h := upperHits n x
  have t := splitLen x (fun y => y ∈ P.flatten)
  have pm : v ∈ sub x (fun y => y ∉ P.flatten) := msub.mpr ⟨hv,no⟩
  have le : (sub x (fun y => y ∉ P.flatten)).length = 0 := by omega
  rw [length_eq_zero_iff.mp le] at pm;contradiction
theorem forced (n : P.flatten.Nodup) (len : P.length = k) (e : hits P x = min k x.length)
    {v : V} (hv : v ∈ x) (no : v ∉ P.flatten) : ∀ p ∈ P, meets x p := by
  have lt : hits P x ≠ x.length := fun eq => no (allOfHits n eq hv)
  apply hitsAll.mp;omega
theorem reaches (n : P.flatten.Nodup) (len : P.length = k)
    (h : ∀ p ∈ P, meets x p) : hits P x = min k x.length := by
  have := hitsAll.mpr h;have := hitBound n x;omega
theorem shortHits (n : P.flatten.Nodup) (nx : x.Nodup) (h : x ⊆ P.flatten)
    (sep : ∀ p ∈ P, ∀ u ∈ x, ∀ v ∈ x, u ∈ p → v ∈ p → u = v) :
    hits P x = x.length := by
  apply Nat.le_antisymm (hitBound n _)
  change x.length ≤ (touch P x).length
  apply injectBound nx (fun v p => v ∈ p)
  · intro v hv;obtain ⟨p,hp,hv'⟩ := mem_flatten.mp (h hv)
    exact ⟨p,msub.mpr ⟨hp,v,hv,hv'⟩,hv'⟩
  · exact fun u hu v hv p hp => sep p (msub.mp hp).1 u hu v hv

theorem singleOrth (n : P.flatten.Nodup) (hx : x.length = 1)
    (h : x ⊆ P.flatten) (hk : 0 < k) : hits P x = min k x.length := by
  have t : ∀ u ∈ x, ∀ v ∈ x, u = v := by
    cases x with
    | nil => simp at hx
    | cons a l => simp at hx;subst l;simp
  have nd : x.Nodup := by cases x with
    | nil => simp
    | cons a l => simp at hx;subst l;simp
  rw [shortHits n nd h (fun _ _ _ hu _ hv _ _ => t _ hu _ hv)];omega

theorem prefixLoop (l : loopless D) : loopless (prefixD D) := by
  rintro (x|y) <;> simp [prefixD,l _]
theorem joinLoop (l : loopless D) : loopless (joinD D) := by
  rintro (x|y) <;> simp [joinD,l _]
theorem extendOptimal (n : U.Nodup) (big : U.length < (k+1)*(s+1)) (optQ : opt U D k Q)
    (hs : 0 < s) :
    let T := fill (board U s k) (fuse (along s k) Q)
    full (board U s k) (path (prefixD D)) T ∧
      norm s T = pi (board U s k) (prefixD D) s ∧
      ∀ p ∈ T, p.length < s → p.length = 1 := by
  let W := along s k
  let R := fuse W Q
  let B := board U s k
  have w := pathMix D s k
  have len : W.length = Q.length := w.num.trans optQ.2.1.symm
  have good : pack B (path (prefixD D)) R := fusePack optQ.1 len w.nd w.incl w.add
  obtain ⟨u,v,mem,_⟩ := fuseFacts len
  have ne (p) (hp : p ∈ R) : s ≤ p.length := by
    obtain ⟨a,ha,q,_,rfl⟩ := mem _ hp
    simp [outside,inside,w.len _ ha]
  have sizeR : R.length = k := by
    have eq := congrArg List.length v;rw [length_map,w.num] at eq;exact eq
  have lenR := mixedSize R
  unfold R at *
  rw [u,v,equalMass w.len,w.num,optQ.2.2.2] at lenR
  have nn : ∀ p ∈ fuse W Q, p ≠ [] := by intro p hp e;have := ne p hp;rw [e] at this;simp at this;omega
  have sg := fun (x : Plus V) (_ : x ∈ B) => pathOne (prefixD D) x
  have h := fillFull (boardN n s k) sg good nn
  refine ⟨h, Nat.le_antisymm ?_ (minNorm h),?_⟩
  · have val := fillWeight (boardN n s k) sg good nn s
    rw [sizeR] at val
    unfold pi;rw [mixValue w big]
    unfold lam at lenR; unfold W at val lenR
    omega
  · intro p hp hlt
    rcases mem_append.mp hp with a|a
    · have := ne _ a;omega
    · obtain ⟨x,_,rfl⟩ := mem_map.mp a;rfl
end Linial

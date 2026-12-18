module
prelude
public import LinialDigraph.Defs
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V W : Type} {U : List V} {P : Fam V} {G : List V → Prop}
theorem least {A : Type} (p : A → Prop) (w : A → Nat) (ex : ∃ a, p a) :
    ∃ a, p a ∧ ∀ b, p b → w a ≤ w b := by
  obtain ⟨x,h⟩ := ex
  suffices ∀ n, ∀ x, p x → w x = n → ∃ a, p a ∧ ∀ b, p b → w a ≤ w b from this _ x h rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx e
    by_cases h : ∃ b, p b ∧ w b < w x
    · obtain ⟨b,hb,hb'⟩ := h
      exact ih _ (by omega : w b < n) b hb rfl
    · exact ⟨x,hx,fun b hb => Nat.le_of_not_gt fun hg => h ⟨b,hb,hg⟩⟩

theorem maxSpec (A : Nat → Prop) (h : A 0) (n : Nat) :
    A (maximum A n) ∧ maximum A n ≤ n ∧ ∀ m, A m → m ≤ n → m ≤ maximum A n := by
  induction n with
  | zero => exact ⟨h,Nat.le_refl _,fun _ _ hm => hm⟩
  | succ n ih =>
    rw [maximum]
    split
    · exact ⟨by assumption,Nat.le_refl _,fun _ _ hm => hm⟩
    · refine ⟨ih.1, Nat.le.step ih.2.1, ?_⟩
      intro m hm le
      apply ih.2.2 m hm
      by_cases hh : m = n+1
      · subst m; contradiction
      omega

theorem nilPack : pack U G [] := by simp [pack]
theorem size (h : pack U G P) : P.flatten.length ≤ U.length := h.1.length_le_of_subset h.2.1
theorem covSpec (U : List V) (G : List V → Prop) (k : Nat) :
    (∃ P, pack U G P ∧ P.length ≤ k ∧ P.flatten.length = cover U G k) ∧
    cover U G k ≤ U.length ∧ ∀ Q, pack U G Q → Q.length ≤ k → Q.flatten.length ≤ cover U G k := by
  have h := maxSpec (fun i => ∃ P, pack U G P ∧ P.length ≤ k ∧ P.flatten.length = i)
    ⟨[],nilPack,Nat.zero_le _,rfl⟩ U.length
  exact ⟨h.1,h.2.1,fun Q hp hl => h.2.2 _ ⟨Q,hp,hl,rfl⟩ (size hp)⟩
theorem savSpec (U : List V) (G : List V → Prop) (s : Nat) :
    (∃ P, pack U G P ∧ P.flatten.length - s*P.length = saving U G s) ∧
    saving U G s ≤ U.length ∧ ∀ Q, pack U G Q → Q.flatten.length ≤ saving U G s + s*Q.length := by
  have h := maxSpec (fun i => ∃ P, pack U G P ∧ P.flatten.length - s*P.length = i)
    ⟨[],nilPack,by simp⟩ U.length
  refine ⟨h.1,h.2.1,fun Q hp => ?_⟩
  have t := h.2.2 _ ⟨Q,hp,rfl⟩ (Nat.le_trans (Nat.sub_le ..) (size hp))
  unfold saving; omega

theorem piece (h : pack U G P) {p} (hp : p ∈ P) : p.Nodup ∧ p ⊆ U ∧ G p :=
  ⟨(pairwise_flatten.mp h.1).1 p hp,fun _ hx => h.2.1 (mem_flatten.mpr ⟨p,hp,hx⟩),h.2.2 p hp⟩
theorem retype {B : List V → Prop} (h : pack U G P)
    (f : ∀ p ∈ P, G p → B p) : pack U B P := ⟨h.1,h.2.1,fun p hp => f p hp (h.2.2 p hp)⟩
theorem flatSub {Q : Fam V} (s : Q.Sublist P) : Q.flatten.Sublist P.flatten := by
  induction s with
  | slnil => exact .refl _
  | cons l _ ih => simpa only [flatten_cons] using ih.trans (List.sublist_append_right l _)
  | cons_cons l _ ih => simpa using ih.append_left l
theorem restrict {Q : Fam V} (h : pack U G P) (s : Q.Sublist P) : pack U G Q :=
  ⟨h.1.sublist (flatSub s), fun _ hx => h.2.1 ((flatSub s).subset hx),fun p hp => h.2.2 p (s.subset hp)⟩

def sub (l : List V) (p : V → Prop) := l.filter fun x => decide (p x)
@[simp] theorem msub {x : V} {l : List V} {p : V → Prop} : x ∈ sub l p ↔ x ∈ l ∧ p x := by simp [sub]
theorem sublist (l : List V) (p : V → Prop) : (sub l p).Sublist l := filter_sublist
theorem split (l : List V) (p : V → Prop) : (sub l p ++ sub l (fun x => ¬p x)).Perm l := by
  simpa [sub] using filter_append_perm (fun x => decide (p x)) l
theorem splitLen (l : List V) (p : V → Prop) :
    (sub l p).length + (sub l fun x => ¬p x).length = l.length := by
  simpa using (split l p).length_eq
theorem coverAll {l u : List V} (hn : l.Nodup) (_hu : u.Nodup) (sub : l ⊆ u) (le : u.length ≤ l.length) :
    u ⊆ l := by
  intro a h
  apply Classical.byContradiction; intro ha
  have he := (nodup_cons.mpr ⟨ha,hn⟩).length_le_of_subset (show a::l ⊆ u by
    intro x hx; rcases mem_cons.mp hx with rfl|hh; exact h; exact sub hh)
  simp only [length_cons] at he; omega
theorem fullMem (h : full U G P) (hu : U.Nodup) : U ⊆ P.flatten :=
  coverAll h.1.1 hu h.1.2.1 (Nat.le_of_eq h.2.1.symm)
theorem mapND {l : List V} (h : l.Nodup) (f : V → W)
    (i : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup :=
  pairwise_map.mpr (Pairwise.imp_of_mem (fun hx hy ne e => ne (i _ hx _ hy e)) h)
theorem injectBound {l : List V} {t : List W} (h : l.Nodup)
    (R : V → W → Prop) (ex : ∀ x ∈ l, ∃ y ∈ t, R x y)
    (inj : ∀ x ∈ l, ∀ z ∈ l, ∀ y ∈ t, R x y → R z y → x = z) : l.length ≤ t.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨y,hy,r⟩ := ex x (by simp)
    let f : V → W := fun z => if hz : z ∈ x::l then (ex z hz).choose else y
    have hf (z) (hz : z ∈ x::l) : f z ∈ t ∧ R z (f z) := by
      simpa only [f,dite_eq_left hz] using (ex z hz).choose_spec
    have n := mapND h f (by
      intro a ha b hb e
      apply inj a ha b hb (f a) (hf a ha).1 (hf a ha).2
      rw [e];exact (hf b hb).2)
    have le := n.length_le_of_subset (show (x::l).map f ⊆ t by
      intro a ha; obtain ⟨b,hb,rfl⟩ := mem_map.mp ha; exact (hf b hb).1)
    simpa only [length_map] using le

theorem packDual (h : pack U G P) {k} (le : P.length ≤ k) : P.flatten.length ≤ cover U G k :=
  (covSpec U G k).2.2 P h le
theorem packSave (h : pack U G P) (s) : P.flatten.length ≤ saving U G s + s * P.length :=
  (savSpec U G s).2.2 P h
end Linial

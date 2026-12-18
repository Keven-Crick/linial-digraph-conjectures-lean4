module
prelude
public import LinialDigraph.Basic
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V : Type} {U : List V} {D : Arc V}
variable {G : List V → Prop} {P : Fam V}
def singles (u : List V) := u.map (fun x => [x])
@[simp] theorem singleFlat (u : List V) : (singles u).flatten = u := by
  induction u <;> simp_all [singles]
def fill (U : List V) (P : Fam V) := P ++ singles (sub U (fun x => x ∉ P.flatten))
theorem fillFull (n : U.Nodup) (sg : ∀ x ∈ U, G [x]) (h : pack U G P) (ne : ∀ p ∈ P, p ≠ []) :
    full U G (fill U P) := by
  let t := sub U (fun x => x ∉ P.flatten)
  have eq : (fill U P).flatten = P.flatten ++ t := by simp [fill,t]
  have nd : (P.flatten++t).Nodup := nodup_append.mpr ⟨h.1,n.sublist (sublist ..),by
    intro x hx y hy e;subst y;exact (msub.mp hy).2 hx⟩
  have pm : (P.flatten++t).Perm U := by
    apply (perm_ext_iff_of_nodup nd n).mpr
    intro x
    rw [mem_append,msub]
    have hx : x ∈ P.flatten → x ∈ U := fun z => h.2.1 z
    grind
  have b : (fill U P).flatten.Perm U := eq.symm ▸ pm
  refine ⟨⟨b.symm.nodup n,b.subset,?_⟩,b.length_eq,?_⟩
  · intro p hp
    rcases mem_append.mp hp with u|v
    · exact h.2.2 _ u
    · obtain ⟨x,hx,rfl⟩ := mem_map.mp v;exact sg _ (msub.mp hx).1
  · intro p hp
    rcases mem_append.mp hp with u|v
    · exact ne _ u
    · obtain ⟨x,_,rfl⟩ := mem_map.mp v;simp
def large (s : Nat) (P : Fam V) := sub P (fun p => s ≤ p.length)
theorem costEq (P : Fam V) (s : Nat) :
    norm s P + (large s P).flatten.length = P.flatten.length + s * (large s P).length := by
  induction P with
  | nil => simp [large,norm,sub]
  | cons p P ih =>
    by_cases e : s ≤ p.length
    · simp [large,norm,sub,e,Nat.min_eq_left e,Nat.mul_succ] at *;omega
    · have hn := Nat.le_of_not_ge e
      simp [large,norm,sub,e,Nat.min_eq_right hn] at *;omega
theorem minNorm {s : Nat} (h : full U G P) :
    U.length - saving U G s ≤ norm s P := by
  have := costEq P s
  have t := packSave (restrict h.1 (sublist P (fun p => s ≤ p.length))) s
  change (large s P).flatten.length ≤ _ + s*(large s P).length at t
  have := h.2.1;omega
theorem normBound (s : Nat) (P : Fam V) : norm s P ≤ s*P.length := by
  induction P with
  | nil => simp [norm]
  | cons p P ih => simp [norm,Nat.mul_succ] at *;omega
theorem normSingles (s : Nat) (U : List V) : norm s (singles U) ≤ U.length := by
  induction U <;> simp_all [norm,singles] <;> omega
theorem fillWeight (n : U.Nodup) (sg : ∀ x ∈ U, G [x]) (h : pack U G P)
    (ne : ∀ p ∈ P, p ≠ []) (s) :
    norm s (fill U P) + P.flatten.length ≤ U.length + s*P.length := by
  have e := (fillFull n sg h ne).2.1
  simp only [fill,flatten_append,singleFlat,length_append] at e
  have := normSingles s (sub U (fun x => x ∉ P.flatten))
  have := normBound s P
  simp only [fill,norm,map_append,sum_append_nat] at *
  omega

theorem live (P : Fam V) : (large 1 P).flatten = P.flatten := by
  induction P with
  | nil => simp [large,sub]
  | cons p P ih => cases p <;> simp [large,sub] at *
                    <;> simp [ih]
theorem liveNe (P : Fam V) : ∀ p ∈ large 1 P, p ≠ [] := by
  intro p hp e;subst p;have := (msub.mp hp).2;simp at this

theorem realizes (n : U.Nodup) (sg : ∀ x ∈ U, G [x]) (s) :
    ∃ Q, full U G Q ∧ norm s Q = U.length - saving U G s := by
  obtain ⟨P,hp,e⟩ := (savSpec U G s).1
  have h : pack U G (large 1 P) := restrict hp (sublist ..)
  have q := fillFull n sg h (liveNe P)
  have le := fillWeight n sg h (liveNe P) s
  rw [live] at le
  have t : s*(large 1 P).length ≤ s*P.length := Nat.mul_le_mul_left s (sublist ..).length_le
  have := minNorm (s:=s) q
  refine ⟨_,q,?_⟩
  by_cases z : saving U G s = 0
  · have b : norm s (fill U (large 1 P)) ≤ (fill U (large 1 P)).flatten.length := by
      generalize fill U (large 1 P) = R
      induction R <;> simp_all only [flatten_nil,length_nil,norm,map_nil,sum_nil,flatten_cons,length_append,map_cons,sum_cons] <;> omega
    have := q.2.1;omega
  · omega
end Linial

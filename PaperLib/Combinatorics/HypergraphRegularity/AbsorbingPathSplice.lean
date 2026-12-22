module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.HypergraphRegularity.TightPathConnector
public import PaperLib.Combinatorics.HypergraphRegularity.TightWalkConnect

import PaperLib.Combinatorics.HypergraphRegularity.DisjointTupleSample
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing Path Splicing and Reservoir Construction

Matching, tight-walk splicing, and absorbing chain / reservoir extraction for Dirac Hamiltonicity.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

private lemma toFin {m : ℕ} {V : Type*} [DecidableEq V] (f : Fin m → V) :
    (List.ofFn f).toFinset = univ.image f := by ext; simp [List.mem_ofFn]

private lemma biU_le {ι V : Type*} [DecidableEq V] {m : ℕ} (s : Finset ι) (f : ι → Fin m → V) :
    #(s.biUnion fun i ↦ univ.image (f i)) ≤ #s * m :=
  card_biUnion_le.trans
    ((sum_le_sum fun i _ ↦ by simpa using card_image_le (f := f i) (s := univ)).trans (by simp))

private lemma nd_app {V : Type*} [DecidableEq V] {a b : List V} (h1 : a.Nodup) (h2 : b.Nodup)
    (h3 : Disjoint a.toFinset b.toFinset) : (a ++ b).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun _ ha _ hb e ↦
    disjoint_left.mp h3 (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr (e ▸ hb))⟩

private lemma chain {k ℓ : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph k V}
    (f p : List V) (h1 : p.Nodup) (h2 : H.IsTightWalk (f ++ p)) (h3 : k - 1 ≤ (f ++ p).length)
    {n : ℕ} (K : Fin n → Fin ℓ → V) (L : Fin n → List V) (U : Fin (n + 1) → Fin (k - 1) → V)
    (W : Fin n → Fin (k - 1) → V) (h4 : (f ++ p).drop ((f ++ p).length - (k - 1)) = List.ofFn (U 0))
    (h5 : ∀ i, (L i).Nodup) (h6 : ∀ i, H.IsTightWalk (L i)) (h7 : ∀ i, k - 1 ≤ (L i).length)
    (h8 : ∀ i, (L i).take (k - 1) = List.ofFn (W i))
    (h9 : ∀ i, (L i).drop ((L i).length - (k - 1)) = List.ofFn (U i.succ))
    (ha : ∀ i, H.IsConnector (U i.castSucc) (W i) (K i))
    (hb : ∀ i, Disjoint p.toFinset (univ.image (K i)))
    (hc : ∀ i, Disjoint p.toFinset (L i).toFinset)
    (hd : ∀ i j, i ≠ j → Disjoint (univ.image (K i)) (univ.image (K j)))
    (he : ∀ i j, i ≠ j → Disjoint (L i).toFinset (L j).toFinset)
    (hf : ∀ i j, Disjoint (univ.image (K i)) (L j).toFinset) :
    ∃ P : List V, P.Nodup ∧ (∃ Q, P = p ++ Q) ∧ H.IsTightWalk (f ++ P) ∧
      (f ++ P).drop ((f ++ P).length - (k - 1)) = List.ofFn (U (Fin.last n)) ∧
      P.toFinset = p.toFinset ∪ (univ.biUnion fun i ↦ univ.image (K i)) ∪
        (univ.biUnion fun i ↦ (L i).toFinset) := by
  induction n with
  | zero => exact ⟨p, h1, ⟨[], by simp⟩, h2, h4, by simp⟩
  | succ n ih =>
    obtain ⟨P, hp, ⟨Q, hq⟩, hw, hpd, hpf⟩ := ih (K ∘ Fin.castSucc) (L ∘ Fin.castSucc)
      (U ∘ Fin.castSucc) (W ∘ Fin.castSucc) h4 (fun _ ↦ h5 _) (fun _ ↦ h6 _) (fun _ ↦ h7 _)
      (fun _ ↦ h8 _) (fun _ ↦ h9 _) (fun _ ↦ ha _) (fun _ ↦ hb _) (fun _ ↦ hc _)
      (fun _ _ h ↦ hd _ _ ((Fin.castSucc_injective _).ne h))
      (fun _ _ h ↦ he _ _ ((Fin.castSucc_injective _).ne h)) (fun _ _ ↦ hf _ _)
    let l := Fin.last n
    have hk1 : Disjoint P.toFinset (List.ofFn (K l)).toFinset := by
      simp only [hpf, toFin, disjoint_union_left, disjoint_biUnion_left, mem_univ, forall_const]
      exact ⟨⟨hb l, fun i ↦ hd _ l (Fin.castSucc_lt_last i).ne⟩, fun i ↦ (hf l _).symm⟩
    have hl1 : Disjoint P.toFinset (L l).toFinset := by
      simp only [hpf, disjoint_union_left, disjoint_biUnion_left, mem_univ, forall_const]
      exact ⟨⟨hc l, fun i ↦ hf _ l⟩, fun i ↦ he _ l (Fin.castSucc_lt_last i).ne⟩
    have hs1 : H.IsTightWalk ((f ++ P ++ List.ofFn (K l)) ++ (L l).take (k - 1)) := by
      have ht : H.IsTightWalk ((f ++ P).drop ((f ++ P).length - (k - 1)) ++
          (List.ofFn (K l) ++ (L l).take (k - 1))) := by
        rw [hpd, h8 l, ← List.append_assoc]; exact (isConnector_iff.mp (ha l)).2.2.2
      simpa [List.append_assoc] using hw.append_of_suffix ht (by rw [hq]; simp at h3 ⊢; omega)
    have hs2 : H.IsTightWalk ((L l).take (k - 1) ++ (L l).drop (k - 1)) := by
      rw [List.take_append_drop]; exact h6 l
    refine ⟨P ++ List.ofFn (K l) ++ L l,
      nd_app (nd_app hp (List.nodup_ofFn.mpr (isConnector_iff.mp (ha l)).1) hk1) (h5 l)
        (by rw [List.toFinset_append, disjoint_union_left, toFin]; exact ⟨hl1, hf l l⟩),
      ⟨Q ++ List.ofFn (K l) ++ L l, by simp [hq, List.append_assoc]⟩,
      by simpa only [List.append_assoc, List.take_append_drop] using
        IsTightWalk.append_mid hs1 hs2 (by simp; have := h7 l; omega), ?_, ?_⟩
    · have hl := h7 l
      rw [show f ++ (P ++ List.ofFn (K l) ++ L l) =
          (f ++ P ++ List.ofFn (K l)) ++ L l by simp [List.append_assoc],
        show Fin.last (n + 1) = l.succ from rfl, ← h9 l, List.drop_append,
        List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
      congr 1; simp; omega
    · ext x; simp only [List.toFinset_append, hpf, toFin, mem_union, mem_biUnion, mem_univ,
        true_and, Fin.exists_fin_succ']
      tauto

private lemma filt_ge {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ} (F : Finset (Fin ℓ → V))
    (S : Finset V) : (#F : ℝ) - ℓ * #S * (Fintype.card V : ℝ) ^ (ℓ - 1) ≤
      #(F.filter fun w ↦ Disjoint (univ.image w) S) := by
  classical
  have h1 : #(F.filter fun w ↦ ¬ Disjoint (univ.image w) S) ≤
      ℓ * #S * Fintype.card V ^ (ℓ - 1) := by
    refine (card_le_card (t := (univ : Finset (Fin ℓ)).biUnion fun i ↦ S.biUnion fun v ↦
        univ.filter fun w : Fin ℓ → V ↦ w i = v) fun w hw ↦ ?_).trans
      (card_biUnion_le.trans ((sum_le_sum (g := fun _ ↦ #S * Fintype.card V ^ (ℓ - 1))
        fun i _ ↦ card_biUnion_le.trans ((sum_le_sum (g := fun _ ↦ Fintype.card V ^ (ℓ - 1))
          fun v _ ↦ ?_).trans (by simp))).trans (by simp [mul_assoc])))
    · rcases not_disjoint_iff.mp (mem_filter.mp hw).2 with ⟨v, h1, h2⟩
      rcases mem_image.mp h1 with ⟨i, _, hi⟩
      exact mem_biUnion.mpr
        ⟨i, mem_univ _, mem_biUnion.mpr ⟨v, h2, mem_filter.mpr ⟨mem_univ _, hi⟩⟩⟩
    · rw [← Fintype.card_subtype]
      simpa [Fintype.card_subtype_compl] using Fintype.card_le_of_injective
        (fun (w : {w : Fin ℓ → V // w i = v}) (t : {t : Fin ℓ // t ≠ i}) ↦ w.val t.val)
        fun a b e ↦ Subtype.ext <| funext fun t ↦
          if ht : t = i then by rw [ht, a.property, b.property] else congrFun e ⟨t, ht⟩
  have := card_filter_add_card_filter_not (s := F) (fun w ↦ Disjoint (univ.image w) S)
  have : (#F : ℝ) ≤ #(F.filter fun w ↦ Disjoint (univ.image w) S) +
      ℓ * #S * (Fintype.card V : ℝ) ^ (ℓ - 1) := by exact_mod_cast (by omega : #F ≤ _)
  linarith

/-- Greedy injective matching when every `w ∈ W` has at least `#W` valid choices in `S`. -/
theorem exists_injective_matching_of_deg {V ι : Type*}
    (W : Finset V) (S : Finset ι) (P : V → ι → Prop) [∀ w i, Decidable (P w i)]
    (hdeg : ∀ w ∈ W, #W ≤ #(S.filter fun i ↦ P w i)) :
    ∃ φ : W → ι, Function.Injective φ ∧ ∀ w : W, φ w ∈ S ∧ P w.val (φ w) := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    refine ⟨fun w ↦ ?_, fun w ↦ ?_, fun w ↦ ?_⟩ <;> exact absurd w.property (notMem_empty _)
  | @insert a W' ha ih =>
    have h1 := card_insert_of_notMem ha
    obtain ⟨φ', h2, h3⟩ := ih fun w hw ↦ by have := hdeg w (mem_insert_of_mem hw); omega
    obtain ⟨i₀, h4, h5⟩ := exists_mem_notMem_of_card_lt_card
      (show #(univ.image φ') < #(S.filter fun i ↦ P a i) by
        have := hdeg a (mem_insert_self a W')
        have : #(univ.image φ') ≤ #W' := by simpa using card_image_le (f := φ') (s := univ)
        omega)
    refine ⟨fun w ↦ if h : w.val = a then i₀
        else φ' ⟨w.val, (mem_insert.mp w.property).resolve_left h⟩,
      fun x y e ↦ ?_, fun w ↦ ?_⟩
    · by_cases h6 : x.val = a <;> by_cases h7 : y.val = a <;>
        simp only [h6, h7, ↓reduceDIte] at e
      · exact Subtype.ext (h6.trans h7.symm)
      · exact absurd (mem_image.mpr ⟨⟨y.val, _⟩, mem_univ _, e.symm⟩) h5
      · exact absurd (mem_image.mpr ⟨⟨x.val, _⟩, mem_univ _, e⟩) h5
      · exact Subtype.ext (congrArg (fun z : W' ↦ z.val) (h2 e))
    · by_cases h6 : w.val = a <;> simp only [h6, ↓reduceDIte]
      · exact mem_filter.mp h4
      · exact h3 ⟨w.val, (mem_insert.mp w.property).resolve_left h6⟩

/-- Prefix of length `m` of a list `L` as a `Fin m`-indexed tuple. -/
def listPre {V : Type*} (m : ℕ) (L : List V) (hL : m ≤ L.length) : Fin m → V :=
  fun i ↦ L[i.val]'(by omega)

/-- Suffix of length `m` of a list `L` as a `Fin m`-indexed tuple. -/
def listSuf {V : Type*} (m : ℕ) (L : List V) (hL : m ≤ L.length) : Fin m → V :=
  fun i ↦ L[L.length - m + i.val]'(by omega)

/-- `List.ofFn (listPre m L hL)` equals `L.take m`. -/
@[simp] lemma ofFn_listPre {V : Type*} (m : ℕ) (L : List V) (hL : m ≤ L.length) :
    List.ofFn (listPre m L hL) = L.take m :=
  List.ext_getElem (by simp; omega) fun _ _ _ ↦ by simp [listPre]

/-- `List.ofFn (listSuf m L hL)` equals `L.drop (L.length - m)`. -/
@[simp] lemma ofFn_listSuf {V : Type*} (m : ℕ) (L : List V) (hL : m ≤ L.length) :
    List.ofFn (listSuf m L hL) = L.drop (L.length - m) :=
  List.ext_getElem (by simp; omega) fun _ _ _ ↦ by simp [listSuf]

/-- Prefix of a duplicate-free list is injective. -/
lemma injective_listPre {V : Type*} {m : ℕ} {L : List V} (hL : m ≤ L.length)
    (hnd : L.Nodup) : Function.Injective (listPre m L hL) := fun _ _ h ↦
  Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)

/-- Suffix of a duplicate-free list is injective. -/
lemma injective_listSuf {V : Type*} {m : ℕ} {L : List V} (hL : m ≤ L.length)
    (hnd : L.Nodup) : Function.Injective (listSuf m L hL) := fun _ _ h ↦
  Fin.ext (by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega)

/-- First `m` entries of a `2 * m`-tuple. -/
def absPre {V : Type*} (m : ℕ) (T : Fin (2 * m) → V) : Fin m → V :=
  fun i ↦ T ⟨i.val, by omega⟩

/-- Last `m` entries of a `2 * m`-tuple. -/
def absSuf {V : Type*} (m : ℕ) (T : Fin (2 * m) → V) : Fin m → V :=
  fun i ↦ T ⟨m + i.val, by omega⟩

/-- `List.ofFn (absPre m T)` equals `(List.ofFn T).take m`. -/
@[simp] lemma ofFn_absPre {V : Type*} (m : ℕ) (T : Fin (2 * m) → V) :
    List.ofFn (absPre m T) = (List.ofFn T).take m :=
  List.ext_getElem (by simp; omega) fun _ _ _ ↦ by simp [absPre]

/-- `List.ofFn (absSuf m T)` equals `(List.ofFn T).drop m`. -/
@[simp] lemma ofFn_absSuf {V : Type*} (m : ℕ) (T : Fin (2 * m) → V) :
    List.ofFn (absSuf m T) = (List.ofFn T).drop m :=
  List.ext_getElem (by simp; omega) fun _ _ _ ↦ by simp [absSuf]

/-- First half of an injective `2 * m`-tuple is injective. -/
lemma injective_absPre {V : Type*} {m : ℕ} {T : Fin (2 * m) → V}
    (hT : Function.Injective T) : Function.Injective (absPre m T) := fun _ _ h ↦
  Fin.ext (by simpa using congrArg Fin.val (hT h))

/-- Second half of an injective `2 * m`-tuple is injective. -/
lemma injective_absSuf {V : Type*} {m : ℕ} {T : Fin (2 * m) → V}
    (hT : Function.Injective T) : Function.Injective (absSuf m T) := fun _ _ h ↦
  Fin.ext (by simpa using congrArg Fin.val (hT h))

/-- Spanning tight path of length `k * M` in a complete `k`-partite subhypergraph `K_k(M)`. -/
theorem tightWalk_of_complete_kpartite {k M : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} (hk : 1 ≤ k) (_hM : 1 ≤ M) (f : Fin k → Fin M → V)
    (hinj : Function.Injective (fun p : Fin k × Fin M ↦ f p.1 p.2))
    (hedges : ∀ σ : Fin k → Fin M, univ.image (fun i : Fin k ↦ f i (σ i)) ∈ H.edges) :
    ∃ L : List V,
      L.length = k * M ∧
      L.Nodup ∧
      L.toFinset = univ.image (fun p : Fin k × Fin M ↦ f p.1 p.2) ∧
      H.IsTightWalk L := by
  let g (p : Fin (k * M)) :=
    f ⟨p.val % k, Nat.mod_lt _ (by omega)⟩ ⟨p.val / k, Nat.div_lt_of_lt_mul p.isLt⟩
  refine ⟨List.ofFn g, List.length_ofFn, List.nodup_ofFn.mpr fun a b h ↦ ?_, ?_, ?_⟩
  · rcases Prod.mk.inj (hinj (a₁ := (_, _)) (a₂ := (_, _)) h) with ⟨h1, h2⟩
    simp only [Fin.mk.injEq] at h1 h2
    exact Fin.ext (by rw [← Nat.div_add_mod a.val k, ← Nat.div_add_mod b.val k, h1, h2])
  · ext x; simp only [List.mem_toFinset, List.mem_ofFn, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨(_, _), hp⟩, fun ⟨⟨r, c⟩, hx⟩ ↦
      ⟨⟨k * c.val + r.val, by nlinarith [c.isLt, r.isLt]⟩,
      by simpa [g, Nat.mul_add_div (by omega : 0 < k), Nat.mod_eq_of_lt r.isLt,
        Nat.div_eq_of_lt r.isLt] using hx⟩⟩
  · rw [isTightWalk_iff]; intro i hi; rw [List.length_ofFn] at hi
    let u (r : Fin k) : Fin k := ⟨(r.val + k - i % k) % k, Nat.mod_lt _ (by omega)⟩
    have h1 (r : Fin k) : (i + (u r).val) % k = r.val := by
      have := Nat.div_add_mod i k; have := Nat.mod_lt i (by omega : 0 < k)
      rw [Nat.add_mod_mod, show i + (r.val + k - i % k) = k * (i / k + 1) + r.val by
        rw [Nat.mul_succ]; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    let σ (r : Fin k) : Fin M := ⟨(i + (u r).val) / k, Nat.div_lt_of_lt_mul (by omega)⟩
    convert hedges σ using 1; ext x; simp only [mem_image, mem_univ, true_and]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨u r, by simpa [g, σ, h1 r] using hr⟩⟩
    let r : Fin k := ⟨(i + j.val) % k, Nat.mod_lt _ (by omega)⟩
    have h2 : (i + (u r).val) % k = (i + j.val) % k := h1 r
    have := Nat.div_add_mod (i + (u r).val) k; have := Nat.div_add_mod (i + j.val) k
    have h3 : (u r).val = j.val := by
      rcases lt_trichotomy ((i + (u r).val) / k) ((i + j.val) / k) with h | h | h <;>
        nlinarith [(u r).isLt, j.isLt]
    exact ⟨r, by simpa [g, σ, r, h3] using hj⟩

private lemma dseq {ℓ q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin q → Finset (Fin ℓ → V)) (B : Finset V)
    (hF : ∀ t, (ℓ : ℝ) * (#B + q * ℓ : ℕ) * (Fintype.card V : ℝ) ^ (ℓ - 1) < #(F t)) :
    ∃ C : Fin q → Fin ℓ → V, (∀ t, C t ∈ F t) ∧ (∀ t, Disjoint (univ.image (C t)) B) ∧
      ∀ a b, a ≠ b → Disjoint (univ.image (C a)) (univ.image (C b)) := by
  have hm (a b : ℕ) (h : a ≤ b) : (ℓ : ℝ) * a * (Fintype.card V : ℝ) ^ (ℓ - 1) ≤
      ℓ * b * (Fintype.card V : ℝ) ^ (ℓ - 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Nat.cast_nonneg _))
      (pow_nonneg (Nat.cast_nonneg _) _)
  induction q with
  | zero => exact ⟨Fin.elim0, by simp, by simp, by simp⟩
  | succ q ih =>
    obtain ⟨C, h1, h2, h3⟩ := ih (F ∘ Fin.castSucc) fun t ↦
      (hm _ _ (Nat.add_le_add_left (Nat.mul_le_mul_right ℓ (Nat.le_succ q)) #B)).trans_lt
        (hF t.castSucc)
    let S := B ∪ (univ : Finset (Fin q)).biUnion fun t ↦ univ.image (C t)
    have h4 : #S ≤ #B + (q + 1) * ℓ :=
      (card_union_le _ _).trans (by have := biU_le univ C; simp at this; nlinarith)
    let G := (F (Fin.last q)).filter fun w ↦ Disjoint (univ.image w) S
    obtain ⟨w, hw⟩ := card_pos.mp (Nat.cast_pos (α := ℝ).mp (by
      have := filt_ge (F (Fin.last q)) S; have := hm _ _ h4; linarith [hF (Fin.last q)] :
        (0 : ℝ) < #G))
    rcases mem_filter.mp hw with ⟨h5, h6⟩
    have h7 (t) : Disjoint (univ.image w) (univ.image (C t)) := h6.mono_right
      ((subset_biUnion_of_mem (fun i ↦ univ.image (C i)) (mem_univ t)).trans subset_union_right)
    refine ⟨Fin.snoc C w, Fin.lastCases (by simpa) fun _ ↦ by simpa using h1 _,
      Fin.lastCases (by simpa using h6.mono_right subset_union_left) fun _ ↦ by simpa using h2 _,
      Fin.lastCases (Fin.lastCases (fun h ↦ absurd rfl h) fun _ _ ↦ by simpa using h7 _)
        fun a ↦ Fin.lastCases (fun _ ↦ by simpa using (h7 a).symm)
          fun b h ↦ by simpa using h3 a b fun e ↦ h (congrArg Fin.castSucc e)⟩

/-- Splices `W` injectively into an absorbing chain `(A, C)`, preserving both endpoints. -/
theorem splice_absorbers_path {k ℓ r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} (hk : 3 ≤ k) (hr : 1 ≤ r)
    (A : Fin r → (Fin (2 * (k - 1)) → V))
    (hA_inj : ∀ j : Fin r, Function.Injective (A j))
    (hA_walk : ∀ j : Fin r, H.IsTightWalk (List.ofFn (A j)))
    (hA_disj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (univ.image (A j₁)) (univ.image (A j₂)))
    (C : Fin (r - 1) → (Fin ℓ → V))
    (hC_conn : ∀ t : Fin (r - 1),
      H.IsConnector (absSuf (k - 1) (A ⟨t.val, by omega⟩))
        (absPre (k - 1) (A ⟨t.val + 1, by omega⟩)) (C t))
    (hC_disjA : ∀ (t : Fin (r - 1)) (j : Fin r), Disjoint (univ.image (C t)) (univ.image (A j)))
    (hC_disj : ∀ t₁ t₂ : Fin (r - 1), t₁ ≠ t₂ → Disjoint (univ.image (C t₁)) (univ.image (C t₂)))
    (W : Finset V)
    (hW_disjA : ∀ j : Fin r, Disjoint W (univ.image (A j)))
    (hW_disjC : ∀ t : Fin (r - 1), Disjoint W (univ.image (C t)))
    (φ : W → Fin r) (hφ_inj : Function.Injective φ)
    (hφ_abs : ∀ w : W, H.IsAbsorber w.val (A (φ w))) :
    ∃ P : List V,
      P.Nodup ∧
      H.IsTightWalk P ∧
      2 * (k - 1) ≤ P.length ∧
      P.take (k - 1) = List.ofFn (absPre (k - 1) (A ⟨0, by omega⟩)) ∧
      P.drop (P.length - (k - 1)) = List.ofFn (absSuf (k - 1) (A ⟨r - 1, by omega⟩)) ∧
      P.toFinset = (univ.biUnion fun j : Fin r ↦ univ.image (A j)) ∪
        (univ.biUnion fun t : Fin (r - 1) ↦ univ.image (C t)) ∪ W := by
  classical
  rcases r with _ | r'; · omega
  let m := k - 1
  let ins (j : Fin (r' + 1)) : List V := if h : ∃ w : W, φ w = j then [h.choose.val] else []
  let seg (j : Fin (r' + 1)) := (List.ofFn (A j)).take m ++ ins j ++ (List.ofFn (A j)).drop m
  have h1 (j) : 2 * m ≤ (seg j).length := by simp [seg, m]; omega
  have h2 (j) : (seg j).Nodup := by
    dsimp [seg, ins]; split_ifs with h
    · rw [List.append_assoc, List.singleton_append, List.nodup_middle, List.take_append_drop,
        List.nodup_cons]
      exact ⟨fun hm ↦ disjoint_left.mp (hW_disjA j) h.choose.property
        (by rwa [← toFin, List.mem_toFinset]), List.nodup_ofFn.mpr (hA_inj j)⟩
    · rw [List.append_nil, List.take_append_drop]; exact List.nodup_ofFn.mpr (hA_inj j)
  have h3 (j) : H.IsTightWalk (seg j) := by
    dsimp [seg, ins]; split_ifs with h
    · have := (isAbsorber_iff.mp (hφ_abs h.choose)).2.2.2; rwa [h.choose_spec] at this
    · rw [List.append_nil, List.take_append_drop]; exact hA_walk j
  have h4 (j) : (seg j).take m = List.ofFn (absPre m (A j)) := by
    rw [ofFn_absPre]; dsimp [seg]
    rw [List.append_assoc, List.take_append_of_le_length (by simp [m]; omega), List.take_take,
      Nat.min_self]
  have h5 (j) : (seg j).drop ((seg j).length - m) = List.ofFn (absSuf m (A j)) := by
    rw [ofFn_absSuf]; dsimp [seg]
    rw [List.drop_append, List.drop_eq_nil_of_le (by simp [m]; omega), List.nil_append,
      List.drop_drop]; congr 1; simp [m]; omega
  have h6 (j x) : x ∈ (seg j).toFinset ↔ x ∈ univ.image (A j) ∨ ∃ w : W, φ w = j ∧ w.val = x := by
    have hi : x ∈ ins j ↔ ∃ w : W, φ w = j ∧ w.val = x := by
      dsimp [ins]; split_ifs with h
      · exact ⟨fun e ↦ ⟨h.choose, h.choose_spec, (List.mem_singleton.mp e).symm⟩,
          fun ⟨w, hw, e⟩ ↦ List.mem_singleton.mpr
            (e.symm.trans (congrArg Subtype.val (hφ_inj (hw.trans h.choose_spec.symm))))⟩
      · exact ⟨fun hx ↦ absurd hx List.not_mem_nil, fun ⟨w, hw, _⟩ ↦ absurd ⟨w, hw⟩ h⟩
    rw [← hi, ← toFin]; conv_rhs => rw [← List.take_append_drop m (List.ofFn (A j))]
    simp only [seg, List.mem_toFinset, List.mem_append]; exact or_right_comm
  have h7 (a b) (e : a ≠ b) : Disjoint (seg a).toFinset (seg b).toFinset :=
    disjoint_left.mpr fun x ha hb ↦ by
      rcases (h6 a x).mp ha with ha | ⟨u, hu, rfl⟩ <;> rcases (h6 b _).mp hb with hb | ⟨v, hv, h⟩
      · exact disjoint_left.mp (hA_disj a b e) ha hb
      · exact disjoint_left.mp (hW_disjA a) v.property (h ▸ ha)
      · exact disjoint_left.mp (hW_disjA b) u.property hb
      · exact e (hu.symm.trans ((congrArg φ (Subtype.ext h.symm)).trans hv))
  have h8 (j t) : Disjoint (seg j).toFinset (univ.image (C t)) :=
    disjoint_left.mpr fun x ha hb ↦ ((h6 j x).mp ha).elim (fun h ↦ disjoint_left.mp (hC_disjA t j)
      hb h) (fun ⟨w, _, e⟩ ↦ disjoint_left.mp (hW_disjC t) (e ▸ w.property) hb)
  obtain ⟨P, hp, ⟨Q, hq⟩, hw, hpd, hpf⟩ := chain (n := r') (H := H) [] (seg 0) (h2 0) (h3 0)
    (by have := h1 0; simp; omega) C (fun t : Fin r' ↦ seg t.succ) (fun j ↦ absSuf m (A j))
    (fun t : Fin r' ↦ absPre m (A t.succ)) (h5 0) (fun _ ↦ h2 _) (fun _ ↦ h3 _)
    (fun t ↦ by have := h1 t.succ; omega) (fun _ ↦ h4 _) (fun _ ↦ h5 _) hC_conn (fun t ↦ h8 0 t)
    (fun t ↦ h7 0 t.succ (Fin.succ_ne_zero t).symm) hC_disj
    (fun _ _ h ↦ h7 _ _ ((Fin.succ_injective _).ne h)) (fun t _ ↦ (h8 _ t).symm)
  refine ⟨P, hp, hw, by rw [hq]; simp; have := h1 0; omega,
    by rw [hq, List.take_append_of_le_length (by have := h1 0; omega), h4 0]; rfl, hpd, ?_⟩
  ext x; rw [hpf]
  have hW : ((∃ w : W, φ w = 0 ∧ w.val = x) ∨ ∃ t : Fin r', ∃ w : W, φ w = t.succ ∧ w.val = x) ↔
      x ∈ W := ⟨by rintro (⟨w, _, rfl⟩ | ⟨_, w, _, rfl⟩) <;> exact w.property, fun h ↦ by
    have : ∃ j : Fin (r' + 1), ∃ w : W, φ w = j ∧ w.val = x := ⟨φ ⟨x, h⟩, ⟨x, h⟩, rfl, rfl⟩
    rwa [Fin.exists_fin_succ] at this⟩
  simp only [mem_union, mem_biUnion, mem_univ, true_and, Fin.exists_fin_succ, h6, exists_or, ← hW]
  constructor <;> rintro (((h | h) | h) | h | h)
  all_goals first | exact Or.inl (Or.inl (Or.inl h)) | exact Or.inr (Or.inl h) |
    exact Or.inl (Or.inr h) | exact Or.inl (Or.inl (Or.inr h)) | exact Or.inr (Or.inr h)

/-- Chains disjoint tight walks `Q` from `A_end` to `A_start` via reservoir connectors `R`. -/
theorem connect_paths_via_reservoir {k ℓ s : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} (hk : 3 ≤ k) (hℓ : k - 1 ≤ ℓ)
    (A_end A_start : Fin (k - 1) → V)
    (Q : Fin s → List V)
    (hQ_nd : ∀ i : Fin s, (Q i).Nodup)
    (hQ_walk : ∀ i : Fin s, H.IsTightWalk (Q i))
    (hQ_len : ∀ i : Fin s, 2 * (k - 1) ≤ (Q i).length)
    (hQ_disj : ∀ i₁ i₂ : Fin s, i₁ ≠ i₂ → Disjoint (Q i₁).toFinset (Q i₂).toFinset)
    (R : Fin (s + 1) → (Fin ℓ → V))
    (hR_disj : ∀ j₁ j₂ : Fin (s + 1), j₁ ≠ j₂ → Disjoint (univ.image (R j₁)) (univ.image (R j₂)))
    (hR_disjQ : ∀ (j : Fin (s + 1)) (i : Fin s), Disjoint (univ.image (R j)) (Q i).toFinset)
    (src dst : Fin (s + 1) → Fin (k - 1) → V)
    (hsrc0 : src 0 = A_end)
    (hsrc_succ : ∀ i : Fin s,
      src i.succ = listSuf (k - 1) (Q i) (by have := hQ_len i; omega))
    (hdst_last : dst (Fin.last s) = A_start)
    (hdst_cast : ∀ i : Fin s,
      dst i.castSucc = listPre (k - 1) (Q i) (by have := hQ_len i; omega))
    (hR_conn : ∀ j : Fin (s + 1), H.IsConnector (src j) (dst j) (R j)) :
    ∃ P : List V,
      P.Nodup ∧
      k - 1 ≤ P.length ∧
      P.toFinset = (univ.biUnion fun j : Fin (s + 1) ↦ univ.image (R j)) ∪
        (univ.biUnion fun i : Fin s ↦ (Q i).toFinset) ∧
      H.IsTightWalk (List.ofFn A_end ++ P ++ List.ofFn A_start) := by
  classical
  obtain ⟨P, hp, _, hw, hpd, hpf⟩ := chain (H := H) (List.ofFn A_end) []
    List.nodup_nil (isTightWalk_iff.mpr fun i hi ↦ by simp at hi; omega) (by simp)
    (R ∘ Fin.castSucc) Q src (dst ∘ Fin.castSucc) (by simp [hsrc0]) hQ_nd hQ_walk
    (fun i ↦ by have := hQ_len i; omega) (fun i ↦ by simp [hdst_cast i])
    (fun i ↦ by simp [hsrc_succ i]) (fun i ↦ hR_conn i.castSucc) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (fun _ _ h ↦ hR_disj _ _ ((Fin.castSucc_injective _).ne h)) hQ_disj
    (fun _ _ ↦ hR_disjQ _ _)
  let l := Fin.last s
  have h1 : Disjoint P.toFinset (List.ofFn (R l)).toFinset := by
    simp only [hpf, toFin, List.toFinset_nil, empty_union, disjoint_union_left,
      disjoint_biUnion_left, mem_univ, forall_const]
    exact ⟨fun i ↦ hR_disj _ l (Fin.castSucc_lt_last i).ne, fun i ↦ (hR_disjQ l i).symm⟩
  refine ⟨P ++ List.ofFn (R l),
    nd_app hp (List.nodup_ofFn.mpr (isConnector_iff.mp (hR_conn l)).1) h1, by simp; omega, ?_, ?_⟩
  · ext x; simp only [List.toFinset_append, hpf, toFin, List.toFinset_nil, empty_union,
      mem_union, mem_biUnion, mem_univ, true_and, Fin.exists_fin_succ']
    tauto
  · have h2 : H.IsTightWalk ((List.ofFn A_end ++ P).drop ((List.ofFn A_end ++ P).length -
        (k - 1)) ++ (List.ofFn (R l) ++ List.ofFn A_start)) := by
      rw [hpd, ← List.append_assoc, ← hdst_last]; exact (isConnector_iff.mp (hR_conn l)).2.2.2
    simpa [List.append_assoc] using hw.append_of_suffix h2 (by simp)

private lemma sb {L ρ c n : ℝ} {d : ℕ} (h1 : 0 < L) (h2 : 0 < ρ) (h3 : 0 < c) (h4 : 0 < n)
    (h5 : 2 * L / ρ ≤ n) (h6 : 1 * n ^ d < 1 / 2 * Real.exp (2 * (ρ * c / (16 * L)) * n)) :
    let m := ⌊ρ * n / L⌋₊
    1 ≤ m ∧ (m : ℝ) ≤ ρ * n / L ∧ ρ * c / (16 * L) * n ≤ (m : ℝ) * c / 8 ∧
      ∀ M ≤ n ^ d, M * Real.exp (-(m : ℝ) * c / 4) < 1 / 2 := by
  have h7 : 2 ≤ ρ * n / L := (le_div_iff₀ h1).mpr (by linarith [(div_le_iff₀ h2).mp h5])
  have h8 : ρ * n / L / 2 ≤ ⌊ρ * n / L⌋₊ := by linarith [Nat.sub_one_lt_floor (ρ * n / L)]
  have h9 : ρ * c / (16 * L) * n ≤ (⌊ρ * n / L⌋₊ : ℝ) * c / 8 := by
    have := mul_le_mul_of_nonneg_right h8 h3.le
    have : ρ * c / (16 * L) * n = ρ * n / L / 2 * c / 8 := by ring
    linarith
  refine ⟨Nat.le_floor (by linarith), Nat.floor_le (by positivity), h9, fun M hM ↦ ?_⟩
  have h0 : n ^ d * Real.exp (-(2 * (ρ * c / (16 * L)) * n)) < 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]; linarith
  exact (mul_le_mul hM (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    (pow_nonneg h4.le _)).trans_lt h0

/-- Extracts a small absorbing chain and disjoint connecting reservoir under Dirac codegree. -/
theorem exists_absorbing_path_and_reservoir.{u} {k : ℕ} (hk : 3 ≤ k)
    {γ' : ℝ} (hγ'_pos : 0 < γ') (hγ'_le : γ' ≤ 1 / 8) :
    ∃ (ℓ : ℕ) (α_abs β_res : ℝ) (N_ar : ℕ),
      k - 1 ≤ ℓ ∧ 0 < α_abs ∧ 0 < β_res ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
        N_ar ≤ Fintype.card V →
        (∀ σ : Finset V, #σ = k - 1 →
          (1 / 2 + γ') * (Fintype.card V : ℝ) ≤ (H.codegree σ : ℝ)) →
        ∃ (r : ℕ) (A : Fin r → (Fin (2 * (k - 1)) → V)) (C : Fin (r - 1) → (Fin ℓ → V))
          (m_res : ℕ) (T_res : Fin m_res → (Fin ℓ → V)) (I_res : Finset (Fin m_res)),
          1 ≤ r ∧
          (∀ j : Fin r, Function.Injective (A j)) ∧
          (∀ j : Fin r, H.IsTightWalk (List.ofFn (A j))) ∧
          (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (univ.image (A j₁)) (univ.image (A j₂))) ∧
          (∀ t : Fin (r - 1),
            H.IsConnector (absSuf (k - 1) (A ⟨t.val, by omega⟩))
              (absPre (k - 1) (A ⟨t.val + 1, by omega⟩)) (C t)) ∧
          (∀ (t : Fin (r - 1)) (j : Fin r), Disjoint (univ.image (C t)) (univ.image (A j))) ∧
          (∀ t₁ t₂ : Fin (r - 1), t₁ ≠ t₂ → Disjoint (univ.image (C t₁)) (univ.image (C t₂))) ∧
          (#((univ.biUnion fun j : Fin r ↦ univ.image (A j)) ∪
            (univ.biUnion fun t : Fin (r - 1) ↦ univ.image (C t))) : ℝ) ≤
            (γ' / 8) * (Fintype.card V : ℝ) ∧
          (∀ v : V, α_abs * (Fintype.card V : ℝ) ≤
            (#((univ : Finset (Fin r)).filter fun j ↦ A j ∈ H.absorbers v) : ℝ)) ∧
          (∀ i₁ ∈ I_res, ∀ i₂ ∈ I_res, i₁ ≠ i₂ →
            Disjoint (univ.image (T_res i₁)) (univ.image (T_res i₂))) ∧
          Disjoint (I_res.biUnion fun i ↦ univ.image (T_res i))
            ((univ.biUnion fun j : Fin r ↦ univ.image (A j)) ∪
              (univ.biUnion fun t : Fin (r - 1) ↦ univ.image (C t))) ∧
          (#(I_res.biUnion fun i ↦ univ.image (T_res i)) : ℝ) ≤
            (α_abs / 4) * (Fintype.card V : ℝ) ∧
          (#(I_res.biUnion fun i ↦ univ.image (T_res i)) : ℝ) ≤
            (γ' / 8) * (Fintype.card V : ℝ) ∧
          (∀ (U V_end : Fin (k - 1) → V), Function.Injective U → Function.Injective V_end →
            β_res * (Fintype.card V : ℝ) ≤
              (#(I_res.filter fun i ↦ T_res i ∈ H.connectors ℓ U V_end) : ℝ)) := by
  obtain ⟨ℓ, c, Nc, hℓ, hc, hC⟩ := exists_many_connectors.{u} hk hγ'_pos hγ'_le
  let La := 2 * (k - 1)
  have h1 : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℝ) < La := Nat.cast_pos.mpr (by omega)
  let ca : ℝ := (γ' / 4) ^ (k - 1)
  let ρa : ℝ := min (ca / (16 * La)) (min (c / (4 * ℓ * (La + ℓ))) (γ' / (8 * (La + ℓ))))
  have h3 : 0 < ρa := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let α : ℝ := ρa * ca / (16 * La)
  let ρr : ℝ := min (c / 2 / (16 * ℓ)) (min (α / 4) (γ' / 8))
  have h4 : 0 < ρr := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let β : ℝ := ρr * (c / 2) / (16 * ℓ)
  obtain ⟨N1, hE1⟩ := exists_nat_mul_pow_lt_half_exp (a := 2 * α) (C := 1) (by positivity) 1
  obtain ⟨N2, hE2⟩ :=
    exists_nat_mul_pow_lt_half_exp (a := 2 * β) (C := 1) (by positivity) (2 * (k - 1))
  let N0 := max (max (⌈4 * (k : ℝ) / γ'⌉₊ + 1) (⌈2 * (La : ℝ) / ρa⌉₊ + 1)) (⌈2 * (ℓ : ℝ) / ρr⌉₊ + 1)
  refine ⟨ℓ, α, β, max (max k Nc) (max (max N1 N2) N0), by omega, by positivity, by positivity,
    fun {V} _ _ H hV hd ↦ ?_⟩
  classical
  set n := Fintype.card V
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hce (x : ℝ) (h : ⌈x⌉₊ ≤ n) : x ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  have ⟨hm1, hml, hma, hmu⟩ := sb h2 h3 (by positivity) hn (hce _ (by omega)) (hE1 n (by omega))
  obtain ⟨Ta, Ia, hId, hIg, hIh⟩ := exists_disjoint_tuple_sample (V := V) (ι := V) (by omega) hm1
    (by omega) (fun v ↦ H.absorbers v) (min_le_left _ _)
    (fun v ↦ card_absorbers_ge hk hγ'_pos (by linarith) hd (hce _ (by omega)) v) hml
    (hmu n (by simp))
  set r := #Ia
  have hr : 1 ≤ r := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < n)
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < α * n)
      ((hma.trans (hIh v)).trans (Nat.cast_le.mpr (card_filter_le _ _)))
  let eA := Ia.equivFin.symm; let A : Fin r → Fin La → V := fun j ↦ Ta (eA j).val
  have hab (j) : ∃ v, H.IsAbsorber v (A j) :=
    let ⟨v, hv⟩ := hIg (eA j).val (eA j).property; ⟨v, mem_absorbers_iff.mp hv⟩
  have hai (j) : Function.Injective (A j) := let ⟨_, h⟩ := hab j; (isAbsorber_iff.mp h).1
  let B := (univ : Finset (Fin r)).biUnion fun j ↦ univ.image (A j)
  have hB : ((#B + (r - 1) * ℓ : ℕ) : ℝ) ≤ ρa * (La + ℓ) * n := by
    have h5 : #B + (r - 1) * ℓ ≤ ⌊ρa * (n : ℝ) / La⌋₊ * (La + ℓ) := by
      have : #B ≤ r * La := by simpa [B] using biU_le univ A
      have : r ≤ ⌊ρa * (n : ℝ) / La⌋₊ := by simpa [r] using card_le_univ Ia
      nlinarith [show r - 1 ≤ r by omega]
    have h6 : ((#B + (r - 1) * ℓ : ℕ) : ℝ) ≤ (⌊ρa * (n : ℝ) / La⌋₊ : ℝ) * (La + ℓ) := by
      exact_mod_cast h5
    have : (1 : ℝ) ≤ La := by exact_mod_cast (by omega : 1 ≤ La)
    nlinarith [(le_div_iff₀ h2).mp hml]
  have hℓb (X : ℝ) (hX : X ≤ ρa * (La + ℓ) * n) :
      (ℓ : ℝ) * X * (n : ℝ) ^ (ℓ - 1) ≤ c / 4 * n ^ ℓ := by
    have h5 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ℓ * (La + ℓ))).mp
      ((min_le_right _ _).trans (min_le_left _ _) : ρa ≤ _)
    have h6 := mul_le_mul_of_nonneg_right
      (show (ℓ : ℝ) * X ≤ c / 4 * n by nlinarith [mul_le_mul_of_nonneg_right h5 hn.le])
      (pow_nonneg hn.le (ℓ - 1))
    rw [mul_assoc (c / 4), ← pow_succ', show ℓ - 1 + 1 = ℓ by omega] at h6; exact h6
  obtain ⟨C, hCc, hCb, hCd⟩ := dseq
    (fun t : Fin (r - 1) ↦ H.connectors ℓ (absSuf (k - 1) (A ⟨t.val, by omega⟩))
      (absPre (k - 1) (A ⟨t.val + 1, by omega⟩))) B fun t ↦
      (hℓb _ hB).trans_lt ((mul_lt_mul_of_pos_right (by linarith) (pow_pos hn ℓ)).trans_le
        (hC H (by omega) hd _ _ (injective_absSuf (hai _)) (injective_absPre (hai _))))
  let Va := B ∪ (univ : Finset (Fin (r - 1))).biUnion fun t ↦ univ.image (C t)
  have hVa : #Va ≤ #B + (r - 1) * ℓ :=
    (card_union_le _ _).trans (by have := biU_le univ C; simp at this; omega)
  let ιr := {p : (Fin (k - 1) → V) × (Fin (k - 1) → V) //
    Function.Injective p.1 ∧ Function.Injective p.2}
  have ⟨hr1, hrl, hrβ, hru⟩ := sb h1 h4 (by positivity) hn (hce _ (by omega)) (hE2 n (by omega))
  obtain ⟨Tr, Ir, h5, h6, h7⟩ := exists_disjoint_tuple_sample (V := V) (ι := ιr) (by omega) hr1
    (by omega) (fun p ↦ (H.connectors ℓ p.val.1 p.val.2).filter fun w ↦ Disjoint (univ.image w) Va)
    (min_le_left _ _)
    (fun p ↦ by
      have := hC H (by omega) hd p.val.1 p.val.2 p.property.1 p.property.2
      have := filt_ge (H.connectors ℓ p.val.1 p.val.2) Va
      have := hℓb (#Va : ℝ) ((Nat.cast_le.mpr hVa).trans hB)
      nlinarith [pow_nonneg hn.le ℓ])
    hrl (hru (Fintype.card ιr) (by
      exact_mod_cast (Fintype.card_subtype_le _).trans_eq (by simp [n, two_mul, pow_add])))
  have hVr : (#(Ir.biUnion fun i ↦ univ.image (Tr i)) : ℝ) ≤ ρr * n :=
    (by exact_mod_cast (biU_le Ir Tr).trans (Nat.mul_le_mul_right ℓ
      (by simpa using card_le_univ Ir)) : _ ≤ (⌊ρr * (n : ℝ) / ℓ⌋₊ : ℝ) * ℓ).trans
      ((le_div_iff₀ h1).mp hrl)
  refine ⟨r, A, C, ⌊ρr * (n : ℝ) / ℓ⌋₊, Tr, Ir, hr, hai,
    fun j ↦ let ⟨_, h⟩ := hab j; (isAbsorber_iff.mp h).2.2.1,
    fun a b h ↦ hId _ (eA a).property _ (eA b).property fun e ↦ h (eA.injective (Subtype.ext e)),
    fun t ↦ mem_connectors_iff.mp (hCc t),
    fun t j ↦ (hCb t).mono_right (subset_biUnion_of_mem (fun i ↦ univ.image (A i)) (mem_univ j)),
    hCd, (Nat.cast_le.mpr hVa).trans (hB.trans (mul_le_mul_of_nonneg_right (by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (La + ℓ))).mp
        ((min_le_right _ _).trans (min_le_right _ _) : ρa ≤ _); linarith) hn.le)),
    fun v ↦ ?_, h5, (disjoint_biUnion_left _ _ _).mpr fun i h ↦ by
      obtain ⟨_, hp⟩ := h6 i h; exact (mem_filter.mp hp).2,
    hVr.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hn.le),
    hVr.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hn.le),
    fun U Ve hU hVe ↦ (hrβ.trans (h7 ⟨(U, Ve), hU, hVe⟩)).trans (Nat.cast_le.mpr (card_le_card
      fun i h ↦ mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp (mem_filter.mp h).2).1⟩))⟩
  have h8 : #((univ : Finset (Fin r)).filter fun j ↦ A j ∈ H.absorbers v) =
      #(Ia.filter fun i ↦ Ta i ∈ H.absorbers v) :=
    card_bij (fun j _ ↦ (eA j).val)
      (fun j h ↦ mem_filter.mpr ⟨(eA j).property, (mem_filter.mp h).2⟩)
      (fun _ _ _ _ h ↦ eA.injective (Subtype.ext h)) fun i h ↦
        ⟨eA.symm ⟨i, (mem_filter.mp h).1⟩, mem_filter.mpr ⟨mem_univ _, by
          simpa only [A, Equiv.apply_symm_apply] using (mem_filter.mp h).2⟩, by simp⟩
  rw [h8]; exact hma.trans (hIh v)

end TauCeti.UniformHypergraph

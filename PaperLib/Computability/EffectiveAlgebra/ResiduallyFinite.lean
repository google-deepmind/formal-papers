module

public import PaperLib.Computability.EffectiveAlgebra.Conjugacy
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.SemidirectProduct

import PaperLib.GroupTheory.Presentation.BooneNovikov
import TauCeti.GroupTheory.Finiteness
import TauCeti.GroupTheory.QuotientGroup.MulAut

/-!
# Effectively Residually Finite Groups and Residual Finiteness of Semidirect Products

Effective residual finiteness (`Group.IsEFRF`) and effective residual finiteness with
co-semi-decidable word problem (`Group.IsEFRFPlus`) in the finite-permutation output format
`Equiv.Perm (Fin k)` (`List ℕ` value tables), generating-set and isomorphism invariance,
decidability of the word problem and computable separating-homomorphism witnesses for
recursively presented `IsEFRFPlus` groups, the criterion that finitely presented residually
finite groups are `IsEFRFPlus`, and residual finiteness of semidirect products `N ⋊[φ] Q` with
finitely generated normal factor `N`.

## Main declarations

- Computable permutation-list encoding (`Equiv.Perm`, `FreeGroup`): `Equiv.Perm.encodeFinList`,
  `Equiv.Perm.decodeFinList`, `Equiv.Perm.decodeFinList_encodeFinList`,
  `Equiv.Perm.decodeFinList_eq_some_iff`, `Equiv.Perm.isSome_decodeFinList_iff`,
  `Equiv.Perm.primrecPred_isSome_decodeFinList`, `Equiv.Perm.computablePred_isSome_decodeFinList`,
  `Equiv.Perm.idFinList`, `Equiv.Perm.compFinList`, `Equiv.Perm.invFinList`,
  `FreeGroup.evalPermList`, `FreeGroup.primrec_evalPermList`, `FreeGroup.computable_evalPermList`,
  `FreeGroup.evalPermList_eq_some`, `FreeGroup.evalPermList_eq_some_idFinList_iff`,
  `FreeGroup.evalPermList_eq_some_encode_one_iff`.
- Effective residual finiteness (`Group`, `MulEquiv`): `Group.IsPermSeparator` (`_def`, `_iff`,
  `.exists_monoidHom`, `.map_ne_one`), `Group.IsEFRF` (`_def`, `_iff`, `.fg`, `.residuallyFinite`),
  `Group.IsEFRFPlus` (`_def`, `_iff`, `.isEFRF`, `.fg`, `.residuallyFinite`),
  `Group.isEFRF_iff_of_surjective`, `Group.isEFRFPlus_iff_of_surjective`, `MulEquiv.isEFRF_iff`,
  `MulEquiv.isEFRFPlus_iff`.
- Algorithmic consequences and finite presentations (`Group`): `Group.IsEFRFPlus.rePred_ne_one`,
  `Group.IsEFRFPlus.exists_computable_separation_of_isRecursivelyPresented`,
  `Group.IsEFRFPlus.hasSolvableWordProblem_of_isRecursivelyPresented`,
  `Group.isEFRFPlus_of_isFinitelyPresented_of_residuallyFinite`.
- Semidirect products and concrete witnesses (`Group`): `Group.ResiduallyFinite.semidirectProduct`,
  `Group.isEFRFPlus_multiplicative_int`, `Group.not_isEFRF_multiplicative_rat`,
  `Group.not_isEFRF_freeGroup_nat`,
  `Group.not_isEFRFPlus_of_isRecursivelyPresented_not_hasSolvableWordProblem`,
  `Group.not_residuallyFinite_of_isFinitelyPresented_not_hasSolvableWordProblem`,
  `Group.exists_isFinitelyPresented_not_isEFRFPlus`.

## References

* Alex Bishop, Eduard Schesler, *A branch group with unsolvable conjugacy problem*,
  arXiv:2509.12161 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

/-! ### 1. Computable Permutation-List Encoding and Free-Group Evaluation -/

namespace Equiv.Perm

/-- Encode a permutation `σ : Equiv.Perm (Fin k)` as the length-`k` list of its values
`[(σ 0).1, ..., (σ (k - 1)).1]`. -/
def encodeFinList {k : ℕ} (σ : Equiv.Perm (Fin k)) : List ℕ :=
  List.ofFn fun i : Fin k ↦ (σ i).val

/-- Definitional unfolding of `Equiv.Perm.encodeFinList`. -/
theorem encodeFinList_def {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    encodeFinList σ = List.ofFn fun i : Fin k ↦ (σ i).val := (rfl)

/-- The encoded list of `σ : Equiv.Perm (Fin k)` has length `k`. -/
@[simp, grind =] theorem length_encodeFinList {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (encodeFinList σ).length = k :=
  List.length_ofFn

/-- Entry lookup in `Equiv.Perm.encodeFinList σ`. -/
@[simp, grind =] theorem getElem_encodeFinList {k : ℕ} (σ : Equiv.Perm (Fin k)) {i : ℕ}
    (hi : i < (encodeFinList σ).length) :
    (encodeFinList σ)[i] = (σ ⟨i, length_encodeFinList σ ▸ hi⟩).val := by
  simp [encodeFinList_def]

/-- Every `Equiv.Perm.encodeFinList σ` has pairwise distinct entries. -/
theorem nodup_encodeFinList {k : ℕ} (σ : Equiv.Perm (Fin k)) : (encodeFinList σ).Nodup :=
  List.nodup_ofFn.mpr fun _ _ h ↦ σ.injective (Fin.ext h)

/-- Every entry of `Equiv.Perm.encodeFinList σ` is strictly less than `k`. -/
theorem mem_encodeFinList_lt {k : ℕ} (σ : Equiv.Perm (Fin k)) {x : ℕ}
    (hx : x ∈ encodeFinList σ) : x < k := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact (σ i).isLt

/-- `Equiv.Perm.encodeFinList` is injective on `Equiv.Perm (Fin k)`. -/
theorem encodeFinList_injective {k : ℕ} :
    Function.Injective (encodeFinList (k := k)) := fun σ τ h ↦ by
  ext i
  have hget := congrArg (fun l : List ℕ ↦ l[i.val]?) h
  simp only [encodeFinList_def, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
  exact hget

/-- List encoding `[0, ..., k - 1]` of the identity permutation on `Fin k`. -/
def idFinList (k : ℕ) : List ℕ := List.range k

/-- Definitional unfolding of `Equiv.Perm.idFinList`. -/
theorem idFinList_def (k : ℕ) : idFinList k = List.range k := (rfl)

/-- The identity permutation on `Fin k` encodes to `Equiv.Perm.idFinList k`. -/
@[simp, grind =] theorem encodeFinList_one (k : ℕ) :
    encodeFinList (1 : Equiv.Perm (Fin k)) = idFinList k := by
  refine List.ext_getElem (by simp [idFinList_def]) fun i hi _ ↦ ?_
  simp [idFinList_def]

/-- `Equiv.Perm.idFinList` is primitive recursive. -/
theorem primrec_idFinList : Primrec idFinList := Primrec.list_range

/-- List-level composition `(l₁, l₂) ↦ l₂.map (l₁.getD · 0)`, matching `encodeFinList (σ₁ * σ₂)`
whenever `l₁` and `l₂` encode `σ₁` and `σ₂`. -/
def compFinList (l₁ l₂ : List ℕ) : List ℕ :=
  l₂.map fun j ↦ l₁.getD j 0

/-- Definitional unfolding of `Equiv.Perm.compFinList`. -/
theorem compFinList_def (l₁ l₂ : List ℕ) :
    compFinList l₁ l₂ = l₂.map fun j ↦ l₁.getD j 0 := (rfl)

/-- `Equiv.Perm.compFinList` computes the encoding of `σ₁ * σ₂`. -/
@[simp, grind =] theorem compFinList_encodeFinList {k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin k)) :
    compFinList (encodeFinList σ₁) (encodeFinList σ₂) = encodeFinList (σ₁ * σ₂) := by
  refine List.ext_getElem (by simp [compFinList_def]) fun i hi _ ↦ ?_
  have hi₂ : i < (encodeFinList σ₂).length := by simpa [compFinList_def] using hi
  have hik : i < k := length_encodeFinList σ₂ ▸ hi₂
  have hj : (σ₂ ⟨i, hik⟩).val < (encodeFinList σ₁).length := by
    rw [length_encodeFinList]; exact (σ₂ ⟨i, hik⟩).isLt
  simp [compFinList_def, List.getD_eq_getElem?_getD, Equiv.Perm.mul_apply]

/-- `Equiv.Perm.compFinList` is primitive recursive. -/
theorem primrec₂_compFinList : Primrec₂ compFinList :=
  (Primrec.list_map Primrec.snd
    ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂

/-- List-level permutation inversion on `Fin k` via `List.idxOf`. -/
def invFinList (k : ℕ) (l : List ℕ) : List ℕ :=
  (List.range k).map fun i ↦ l.idxOf i

/-- Definitional unfolding of `Equiv.Perm.invFinList`. -/
theorem invFinList_def (k : ℕ) (l : List ℕ) :
    invFinList k l = (List.range k).map fun i ↦ l.idxOf i := (rfl)

/-- `Equiv.Perm.invFinList k` computes the encoding of `σ⁻¹`. -/
@[simp, grind =] theorem invFinList_encodeFinList {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    invFinList k (encodeFinList σ) = encodeFinList σ⁻¹ := by
  refine List.ext_getElem (by simp [invFinList_def]) fun i hi _ ↦ ?_
  have hik : i < k := by simpa [invFinList_def] using hi
  simp only [invFinList_def, List.getElem_map, List.getElem_range, getElem_encodeFinList]
  let y : Fin k := σ⁻¹ ⟨i, hik⟩
  have hy_mem : i ∈ encodeFinList σ := by
    rw [encodeFinList_def, List.mem_ofFn]
    exact ⟨y, by simp [y]⟩
  have hy_lt : y.val < (encodeFinList σ).length := by rw [length_encodeFinList]; exact y.isLt
  have hidx_lt : (encodeFinList σ).idxOf i < (encodeFinList σ).length :=
    List.idxOf_lt_length_iff.mpr hy_mem
  have hval : (encodeFinList σ)[(encodeFinList σ).idxOf i] = (encodeFinList σ)[y.val] := by
    rw [List.getElem_idxOf hidx_lt, getElem_encodeFinList]
    simp [y]
  exact (List.Nodup.getElem_inj_iff (nodup_encodeFinList σ)).mp hval

/-- `Equiv.Perm.invFinList` is primitive recursive. -/
theorem primrec₂_invFinList : Primrec₂ invFinList :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (Primrec.list_idxOf.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂

/-- Decode a list `l : List ℕ` into `Equiv.Perm (Fin k)` iff `l.length = k`, every entry is
`< k`, and `l.Nodup`. -/
noncomputable def decodeFinList (k : ℕ) (l : List ℕ) : Option (Equiv.Perm (Fin k)) :=
  if h : l.length = k ∧ (∀ x ∈ l, x < k) ∧ l.Nodup then
    let g : Fin k → Fin k := fun i ↦ ⟨l[i.val]'(h.1.symm ▸ i.isLt), h.2.1 _ (List.getElem_mem _)⟩
    have hg : Function.Injective g := fun _ _ hij ↦
      Fin.ext <| (List.Nodup.getElem_inj_iff h.2.2).mp (Fin.mk.inj hij)
    some (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg))
  else none

/-- Definitional unfolding of `Equiv.Perm.decodeFinList`. -/
theorem decodeFinList_def (k : ℕ) (l : List ℕ) :
    decodeFinList k l =
      if h : l.length = k ∧ (∀ x ∈ l, x < k) ∧ l.Nodup then
        let g : Fin k → Fin k :=
            fun i ↦ ⟨l[i.val]'(h.1.symm ▸ i.isLt), h.2.1 _ (List.getElem_mem _)⟩
        have hg : Function.Injective g := fun _ _ hij ↦
          Fin.ext <| (List.Nodup.getElem_inj_iff h.2.2).mp (Fin.mk.inj hij)
        some (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg))
      else none := (rfl)

/-- Decoding the list encoding of `σ : Equiv.Perm (Fin k)` recovers `some σ`. -/
@[simp, grind =] theorem decodeFinList_encodeFinList {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    decodeFinList k (encodeFinList σ) = some σ := by
  have hcond : (encodeFinList σ).length = k ∧ (∀ x ∈ encodeFinList σ, x < k) ∧
      (encodeFinList σ).Nodup :=
    ⟨length_encodeFinList σ, fun _ hx ↦ mem_encodeFinList_lt σ hx, nodup_encodeFinList σ⟩
  rw [decodeFinList_def]
  split_ifs
  ext i
  simp

/-- A list `l` decodes to `some σ` in `Equiv.Perm (Fin k)` iff `encodeFinList σ = l`. -/
@[grind =] theorem decodeFinList_eq_some_iff {k : ℕ} {l : List ℕ} {σ : Equiv.Perm (Fin k)} :
    decodeFinList k l = some σ ↔ encodeFinList σ = l := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ decodeFinList_encodeFinList σ⟩
  rw [decodeFinList_def] at h
  split_ifs at h with hcond
  · cases h
    refine List.ext_getElem (by simp [hcond.1]) fun i hi _ ↦ ?_
    simp

/-- A list `l` decodes to a permutation of `Fin k` iff `l.length = k`, all entries are `< k`,
and `l.Nodup`. -/
@[simp, grind =] theorem isSome_decodeFinList_iff {k : ℕ} {l : List ℕ} :
    (decodeFinList k l).isSome ↔ l.length = k ∧ (∀ x ∈ l, x < k) ∧ l.Nodup := by
  rw [decodeFinList_def]
  split_ifs with hcond
  · exact ⟨fun _ ↦ hcond, fun _ ↦ rfl⟩
  · simp [hcond]

private lemma list_nodup_iff_range_getElem?_ne (l : List ℕ) :
    l.Nodup ↔ ∀ i ∈ List.range l.length, ∀ j ∈ List.range i, l[j]? ≠ l[i]? := by
  refine ⟨fun hnod i hi j hj hget ↦ ?_, fun h ↦ List.nodup_iff_injective_getElem.mpr ?_⟩
  · have hil : i < l.length := List.mem_range.mp hi
    have hji : j < i := List.mem_range.mp hj
    have hjl : j < l.length := hji.trans hil
    rw [List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hil, Option.some.injEq] at hget
    exact hji.ne ((List.Nodup.getElem_inj_iff hnod).mp hget)
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hne' := h j.val (List.mem_range.mpr j.isLt) i.val (List.mem_range.mpr hlt)
      rw [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt] at hne'
      exact hne' (congrArg some hij)
    · have hne' := h i.val (List.mem_range.mpr i.isLt) j.val (List.mem_range.mpr hgt)
      rw [List.getElem?_eq_getElem j.isLt, List.getElem?_eq_getElem i.isLt] at hne'
      exact hne' (congrArg some hij.symm)

private lemma primrecPred_list_nodup_nat : PrimrecPred (List.Nodup : List ℕ → Prop) := by
  have hget : PrimrecRel fun (j : ℕ) (p : List ℕ × ℕ) ↦ p.1[j]? ≠ p.1[p.2]? :=
    (Primrec.eq.comp
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd))).not.primrecRel
  have hinner : PrimrecRel fun (i : ℕ) (l : List ℕ) ↦ ∀ j ∈ List.range i, l[j]? ≠ l[i]? :=
    ((PrimrecRel.forall_mem_list hget).comp (Primrec.list_range.comp Primrec.fst)
      (Primrec.snd.pair Primrec.fst)).primrecRel
  have houter : PrimrecPred fun l : List ℕ ↦
      ∀ i ∈ List.range l.length, ∀ j ∈ List.range i, l[j]? ≠ l[i]? :=
    (PrimrecRel.forall_mem_list hinner).comp
      (Primrec.list_range.comp Primrec.list_length) Primrec.id
  exact houter.of_eq fun l ↦ (list_nodup_iff_range_getElem?_ne l).symm

/-- Decodability of `(k, l)` as a permutation of `Fin k` is primitive recursive. -/
theorem primrecPred_isSome_decodeFinList :
    PrimrecPred fun p : ℕ × List ℕ ↦ (decodeFinList p.1 p.2).isSome := by
  have hlen : PrimrecPred fun p : ℕ × List ℕ ↦ p.2.length = p.1 :=
    Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst
  have hlt : PrimrecPred fun p : ℕ × List ℕ ↦ ∀ x ∈ p.2, x < p.1 :=
    (PrimrecRel.forall_mem_list Primrec.nat_lt.primrecRel).comp Primrec.snd Primrec.fst
  have hnod : PrimrecPred fun p : ℕ × List ℕ ↦ p.2.Nodup :=
    primrecPred_list_nodup_nat.comp Primrec.snd
  exact ((hlen.and hlt).and hnod).of_eq fun p ↦
    ((and_assoc).trans isSome_decodeFinList_iff.symm)

/-- Decodability of `(k, l)` as a permutation of `Fin k` is computable. -/
theorem computablePred_isSome_decodeFinList :
    ComputablePred fun p : ℕ × List ℕ ↦ (decodeFinList p.1 p.2).isSome :=
  primrecPred_isSome_decodeFinList.computablePred

end Equiv.Perm

namespace FreeGroup

/-- Total computable evaluation of a free-group word `w : FreeGroup (Fin n)` along a tuple
`f : Fin n → List ℕ` encoding permutations in `Equiv.Perm (Fin k)`; returns `none` if any
`f i` fails `Equiv.Perm.decodeFinList k`. -/
def evalPermList (n k : ℕ) (f : Fin n → List ℕ) (w : FreeGroup (Fin n)) : Option (List ℕ) :=
  if ∀ i : Fin n, (f i).length = k ∧ (∀ x ∈ f i, x < k) ∧ (f i).Nodup then
    some <| w.primToWord.foldl
      (fun acc (p : Fin n × Bool) ↦
        Equiv.Perm.compFinList acc (if p.2 then f p.1 else Equiv.Perm.invFinList k (f p.1)))
      (Equiv.Perm.idFinList k)
  else none

/-- Definitional unfolding of `FreeGroup.evalPermList`. -/
theorem evalPermList_def (n k : ℕ) (f : Fin n → List ℕ) (w : FreeGroup (Fin n)) :
    evalPermList n k f w =
      if ∀ i : Fin n, (f i).length = k ∧ (∀ x ∈ f i, x < k) ∧ (f i).Nodup then
        some <| w.primToWord.foldl
          (fun acc (p : Fin n × Bool) ↦
            Equiv.Perm.compFinList acc (if p.2 then f p.1 else Equiv.Perm.invFinList k (f p.1)))
          (Equiv.Perm.idFinList k)
      else none := (rfl)

/-- For fixed `n : ℕ`, `FreeGroup.evalPermList n` is primitive recursive in `((k, f), w)`. -/
theorem primrec_evalPermList (n : ℕ) :
    Primrec fun q : (ℕ × (Fin n → List ℕ)) × FreeGroup (Fin n) ↦
      evalPermList n q.1.1 q.1.2 q.2 := by
  have hvalid : PrimrecPred fun q : (ℕ × (Fin n → List ℕ)) × FreeGroup (Fin n) ↦
      ∀ i : Fin n, (q.1.2 i).length = q.1.1 ∧ (∀ x ∈ q.1.2 i, x < q.1.1) ∧ (q.1.2 i).Nodup := by
    have hrel : PrimrecRel fun (i : Fin n) (q : (ℕ × (Fin n → List ℕ)) × FreeGroup (Fin n)) ↦
        (Equiv.Perm.decodeFinList q.1.1 (q.1.2 i)).isSome :=
      (Equiv.Perm.primrecPred_isSome_decodeFinList.comp
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair
          (Primrec.fin_app.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
            Primrec.fst))).primrecRel
    exact ((PrimrecRel.forall_mem_list hrel).comp
      (Primrec.const (List.finRange n)) Primrec.id).of_eq fun _ ↦ by
        simp [Equiv.Perm.isSome_decodeFinList_iff]
  have hletter : Primrec fun r : ((ℕ × (Fin n → List ℕ)) × FreeGroup (Fin n)) ×
      (List ℕ × (Fin n × Bool)) ↦
      if r.2.2.2 then r.1.1.2 r.2.2.1 else Equiv.Perm.invFinList r.1.1.1 (r.1.1.2 r.2.2.1) :=
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const true))
      (Primrec.fin_app.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Equiv.Perm.primrec₂_invFinList.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fin_app.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
  have hstep : Primrec₂ fun (q : (ℕ × (Fin n → List ℕ)) × FreeGroup (Fin n))
      (r : List ℕ × (Fin n × Bool)) ↦
      Equiv.Perm.compFinList r.1
        (if r.2.2 then q.1.2 r.2.1 else Equiv.Perm.invFinList q.1.1 (q.1.2 r.2.1)) :=
    (Equiv.Perm.primrec₂_compFinList.comp (Primrec.fst.comp Primrec.snd) hletter).to₂
  have hfold : Primrec fun q : (ℕ × (Fin n → List ℕ)) × FreeGroup (Fin n) ↦
      q.2.primToWord.foldl
        (fun acc (p : Fin n × Bool) ↦
          Equiv.Perm.compFinList acc
            (if p.2 then q.1.2 p.1 else Equiv.Perm.invFinList q.1.1 (q.1.2 p.1)))
        (Equiv.Perm.idFinList q.1.1) :=
    Primrec.list_foldl (primrec_primToWord.comp Primrec.snd)
      (Equiv.Perm.primrec_idFinList.comp (Primrec.fst.comp Primrec.fst)) hstep
  exact (Primrec.ite hvalid (Primrec.option_some.comp hfold) (Primrec.const none)).of_eq fun _ ↦
    rfl

/-- For fixed `n : ℕ`, `FreeGroup.evalPermList n` is computable in `((k, f), w)`. -/
theorem computable_evalPermList (n : ℕ) :
    Computable fun q : (ℕ × (Fin n → List ℕ)) × FreeGroup (Fin n) ↦
      evalPermList n q.1.1 q.1.2 q.2 :=
  (primrec_evalPermList n).to_comp

private lemma list_foldl_encodeFinList {n k : ℕ} {f : Fin n → List ℕ}
    {σ : Fin n → Equiv.Perm (Fin k)}
    (hσ : ∀ i : Fin n, Equiv.Perm.decodeFinList k (f i) = some (σ i))
    (L : List (Fin n × Bool)) (acc : Equiv.Perm (Fin k)) :
    L.foldl
        (fun l (p : Fin n × Bool) ↦
          Equiv.Perm.compFinList l (if p.2 then f p.1 else Equiv.Perm.invFinList k (f p.1)))
        (Equiv.Perm.encodeFinList acc) =
      Equiv.Perm.encodeFinList
        (acc * (L.map fun p : Fin n × Bool ↦ cond p.2 (σ p.1) (σ p.1)⁻¹).prod) := by
  have hf : ∀ i, f i = Equiv.Perm.encodeFinList (σ i) := fun i ↦
    (Equiv.Perm.decodeFinList_eq_some_iff.mp (hσ i)).symm
  induction L generalizing acc with
  | nil => simp
  | cons p tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    have hp : (if p.2 then f p.1 else Equiv.Perm.invFinList k (f p.1)) =
        Equiv.Perm.encodeFinList (cond p.2 (σ p.1) (σ p.1)⁻¹) := by
      cases p.2 <;> simp [hf p.1]
    rw [hp, Equiv.Perm.compFinList_encodeFinList]
    exact ih (acc * cond p.2 (σ p.1) (σ p.1)⁻¹)

/-- Soundness of `FreeGroup.evalPermList`: when every `f i` decodes to `σ i : Equiv.Perm (Fin k)`,
`evalPermList n k f w` equals `some (Equiv.Perm.encodeFinList (FreeGroup.lift σ w))`. -/
theorem evalPermList_eq_some {n k : ℕ} {f : Fin n → List ℕ} {σ : Fin n → Equiv.Perm (Fin k)}
    (hσ : ∀ i : Fin n, Equiv.Perm.decodeFinList k (f i) = some (σ i))
    (w : FreeGroup (Fin n)) :
    evalPermList n k f w = some (Equiv.Perm.encodeFinList (FreeGroup.lift σ w)) := by
  have hdom : ∀ i : Fin n, (f i).length = k ∧ (∀ x ∈ f i, x < k) ∧ (f i).Nodup := fun i ↦
    Equiv.Perm.isSome_decodeFinList_iff.mp (by simp [hσ i])
  rw [evalPermList_def, ite_eq_left_iff.mpr fun hc ↦ (hc hdom).elim]
  congr 1
  rw [← Equiv.Perm.encodeFinList_one k, list_foldl_encodeFinList hσ, one_mul]
  conv_rhs => rw [← mk_primToWord w, lift_mk]

/-- `FreeGroup.evalPermList n k f w = some (Equiv.Perm.idFinList k)` iff `FreeGroup.lift σ w = 1`,
whenever each `f i` decodes to `σ i`. -/
theorem evalPermList_eq_some_idFinList_iff {n k : ℕ} {f : Fin n → List ℕ}
    {σ : Fin n → Equiv.Perm (Fin k)}
    (hσ : ∀ i : Fin n, Equiv.Perm.decodeFinList k (f i) = some (σ i))
    (w : FreeGroup (Fin n)) :
    evalPermList n k f w = some (Equiv.Perm.idFinList k) ↔ FreeGroup.lift σ w = 1 := by
  rw [evalPermList_eq_some hσ w, Option.some.injEq, ← Equiv.Perm.encodeFinList_one k]
  exact Equiv.Perm.encodeFinList_injective.eq_iff

/-- `FreeGroup.evalPermList n k f w = some (encodeFinList 1)` iff `FreeGroup.lift σ w = 1`,
whenever each `f i` decodes to `σ i`. -/
theorem evalPermList_eq_some_encode_one_iff {n k : ℕ} {f : Fin n → List ℕ}
    {σ : Fin n → Equiv.Perm (Fin k)}
    (hσ : ∀ i : Fin n, Equiv.Perm.decodeFinList k (f i) = some (σ i))
    (w : FreeGroup (Fin n)) :
    evalPermList n k f w = some (Equiv.Perm.encodeFinList (1 : Equiv.Perm (Fin k))) ↔
      FreeGroup.lift σ w = 1 := by
  simpa using evalPermList_eq_some_idFinList_iff hσ w

end FreeGroup

/-! ### 2. Effectively Residually Finite Groups (`IsEFRF`, `IsEFRFPlus`) -/

namespace Group

/-- An encoded finite-permutation pair `p = (k, f) : ℕ × (Fin n → List ℕ)` separates a word
`w : FreeGroup (Fin n)` relative to `φ : FreeGroup (Fin n) →* G` when `f` decodes to a tuple
`σ : Fin n → Equiv.Perm (Fin k)` whose lifted homomorphism `FreeGroup.lift σ` annihilates
`φ.ker` while sending `w` to a non-identity permutation. -/
def IsPermSeparator {G : Type u} [Group G] {n : ℕ} (φ : FreeGroup (Fin n) →* G)
    (w : FreeGroup (Fin n)) (p : ℕ × (Fin n → List ℕ)) : Prop :=
  ∃ σ : Fin n → Equiv.Perm (Fin p.1),
    (∀ i, Equiv.Perm.decodeFinList p.1 (p.2 i) = some (σ i)) ∧
      φ.ker ≤ (FreeGroup.lift σ).ker ∧ FreeGroup.lift σ w ≠ 1

/-- Definitional unfolding of `Group.IsPermSeparator`. -/
theorem isPermSeparator_def {G : Type u} [Group G] {n : ℕ} (φ : FreeGroup (Fin n) →* G)
    (w : FreeGroup (Fin n)) (p : ℕ × (Fin n → List ℕ)) :
    IsPermSeparator φ w p = ∃ σ : Fin n → Equiv.Perm (Fin p.1),
      (∀ i, Equiv.Perm.decodeFinList p.1 (p.2 i) = some (σ i)) ∧
        φ.ker ≤ (FreeGroup.lift σ).ker ∧ FreeGroup.lift σ w ≠ 1 := (rfl)

/-- Equivalence characterization of `Group.IsPermSeparator`. -/
@[simp, grind =] theorem isPermSeparator_iff {G : Type u} [Group G] {n : ℕ}
    {φ : FreeGroup (Fin n) →* G} {w : FreeGroup (Fin n)} {p : ℕ × (Fin n → List ℕ)} :
    IsPermSeparator φ w p ↔ ∃ σ : Fin n → Equiv.Perm (Fin p.1),
      (∀ i, Equiv.Perm.decodeFinList p.1 (p.2 i) = some (σ i)) ∧
        φ.ker ≤ (FreeGroup.lift σ).ker ∧ FreeGroup.lift σ w ≠ 1 := Iff.rfl

/-- Any separating permutation pair `(k, f)` for a surjective generating map
`φ : FreeGroup (Fin n) →* G` induces a group homomorphism `ψ : G →* Equiv.Perm (Fin k)` separating
`φ w` from `1`. -/
theorem IsPermSeparator.exists_monoidHom {G : Type u} [Group G] {n : ℕ}
    {φ : FreeGroup (Fin n) →* G} (hφ : Function.Surjective φ) {w : FreeGroup (Fin n)}
    {p : ℕ × (Fin n → List ℕ)} (hp : IsPermSeparator φ w p) :
    ∃ ψ : G →* Equiv.Perm (Fin p.1), ψ (φ w) ≠ 1 ∧ ∀ u, ψ (φ u) = FreeGroup.lift (fun i ↦
      (Equiv.Perm.decodeFinList p.1 (p.2 i)).getD 1) u := by
  obtain ⟨σ, hσ, hker, hw⟩ := isPermSeparator_iff.mp hp
  let e : G ≃* FreeGroup (Fin n) ⧸ φ.ker :=
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm
  let ψ : G →* Equiv.Perm (Fin p.1) :=
    (QuotientGroup.lift φ.ker (FreeGroup.lift σ) hker).comp e.toMonoidHom
  have hcomp : ∀ u : FreeGroup (Fin n), ψ (φ u) = FreeGroup.lift σ u := fun u ↦ by
    change QuotientGroup.lift φ.ker (FreeGroup.lift σ) hker (e (φ u)) = _
    have heq : e (φ u) = QuotientGroup.mk u := e.symm.injective (by
      change e.symm (e (φ u)) = e.symm (QuotientGroup.mk u)
      rw [e.symm_apply_apply]
      rfl)
    rw [heq, QuotientGroup.lift_mk]
  refine ⟨ψ, by rwa [hcomp w], fun u ↦ ?_⟩
  rw [hcomp u]
  congr 1
  ext i
  simp [hσ i]

/-- A separating permutation pair for `w` guarantees `φ w ≠ 1`. -/
theorem IsPermSeparator.map_ne_one {G : Type u} [Group G] {n : ℕ}
    {φ : FreeGroup (Fin n) →* G} {w : FreeGroup (Fin n)} {p : ℕ × (Fin n → List ℕ)}
    (hp : IsPermSeparator φ w p) : φ w ≠ 1 := by
  obtain ⟨_, _, hker, hw⟩ := isPermSeparator_iff.mp hp
  intro h1
  exact hw (MonoidHom.mem_ker.mp (hker (MonoidHom.mem_ker.mpr h1)))

/-- A group `G` is **effectively residually finite** (`Group.IsEFRF`) if it admits a finite
generating surjection `φ : FreeGroup (Fin n) →* G` and a partial computable map
`M : FreeGroup (Fin n) →. (ℕ × (Fin n → List ℕ))` halting on every word `w` with `φ w ≠ 1` and
returning a separating finite-permutation homomorphism. -/
def IsEFRF (G : Type u) [Group G] : Prop :=
  ∃ (n : ℕ) (φ : FreeGroup (Fin n) →* G), Function.Surjective φ ∧
    ∃ M : FreeGroup (Fin n) →. (ℕ × (Fin n → List ℕ)), Partrec M ∧
      ∀ w, φ w ≠ 1 → ∃ hw : (M w).Dom, IsPermSeparator φ w ((M w).get hw)

/-- Definitional unfolding of `Group.IsEFRF`. -/
theorem isEFRF_def (G : Type u) [Group G] :
    IsEFRF G = ∃ (n : ℕ) (φ : FreeGroup (Fin n) →* G), Function.Surjective φ ∧
      ∃ M : FreeGroup (Fin n) →. (ℕ × (Fin n → List ℕ)), Partrec M ∧
        ∀ w, φ w ≠ 1 → ∃ hw : (M w).Dom, IsPermSeparator φ w ((M w).get hw) := (rfl)

/-- Characterization of `Group.IsEFRF`. -/
@[simp, grind =] theorem isEFRF_iff {G : Type u} [Group G] :
    IsEFRF G ↔ ∃ (n : ℕ) (φ : FreeGroup (Fin n) →* G), Function.Surjective φ ∧
      ∃ M : FreeGroup (Fin n) →. (ℕ × (Fin n → List ℕ)), Partrec M ∧
        ∀ w, φ w ≠ 1 → ∃ hw : (M w).Dom, IsPermSeparator φ w ((M w).get hw) := Iff.rfl

/-- A group `G` is **effectively residually finite with co-semi-decidable word problem**
(`Group.IsEFRFPlus`, $\mathrm{EFRF}^+$) if it admits a finite generating surjection
`φ : FreeGroup (Fin n) →* G` and a partial computable map
`M : FreeGroup (Fin n) →. (ℕ × (Fin n → List ℕ))` whose halting domain is precisely
`{w | φ w ≠ 1}` and whose outputs are separating finite-permutation homomorphisms. -/
def IsEFRFPlus (G : Type u) [Group G] : Prop :=
  ∃ (n : ℕ) (φ : FreeGroup (Fin n) →* G), Function.Surjective φ ∧
    ∃ M : FreeGroup (Fin n) →. (ℕ × (Fin n → List ℕ)), Partrec M ∧
      ∀ w, (φ w ≠ 1 ↔ (M w).Dom) ∧ (∀ hw : (M w).Dom, IsPermSeparator φ w ((M w).get hw))

/-- Definitional unfolding of `Group.IsEFRFPlus`. -/
theorem isEFRFPlus_def (G : Type u) [Group G] :
    IsEFRFPlus G = ∃ (n : ℕ) (φ : FreeGroup (Fin n) →* G), Function.Surjective φ ∧
      ∃ M : FreeGroup (Fin n) →. (ℕ × (Fin n → List ℕ)), Partrec M ∧
        ∀ w, (φ w ≠ 1 ↔ (M w).Dom) ∧ (∀ hw : (M w).Dom, IsPermSeparator φ w ((M w).get hw)) :=
  (rfl)

/-- Characterization of `Group.IsEFRFPlus`. -/
@[simp, grind =] theorem isEFRFPlus_iff {G : Type u} [Group G] :
    IsEFRFPlus G ↔ ∃ (n : ℕ) (φ : FreeGroup (Fin n) →* G), Function.Surjective φ ∧
      ∃ M : FreeGroup (Fin n) →. (ℕ × (Fin n → List ℕ)), Partrec M ∧
        ∀ w, (φ w ≠ 1 ↔ (M w).Dom) ∧ (∀ hw : (M w).Dom, IsPermSeparator φ w ((M w).get hw)) :=
  Iff.rfl

/-- Every `IsEFRFPlus` group is `IsEFRF`. -/
theorem IsEFRFPlus.isEFRF {G : Type u} [Group G] (hG : IsEFRFPlus G) : IsEFRF G := by
  obtain ⟨n, φ, hφ, M, hM, hspec⟩ := isEFRFPlus_iff.mp hG
  exact isEFRF_iff.mpr ⟨n, φ, hφ, M, hM, fun w hw ↦
    let hdom := (hspec w).1.mp hw
    ⟨hdom, (hspec w).2 hdom⟩⟩

/-- Every `IsEFRF` group is finitely generated. -/
theorem IsEFRF.fg {G : Type u} [Group G] (hG : IsEFRF G) : Group.FG G :=
  let ⟨_, _, hφ, _⟩ := isEFRF_iff.mp hG
  Group.fg_of_surjective hφ

/-- Every `IsEFRFPlus` group is finitely generated. -/
theorem IsEFRFPlus.fg {G : Type u} [Group G] (hG : IsEFRFPlus G) : Group.FG G :=
  hG.isEFRF.fg

/-- Every `IsEFRF` group is residually finite. -/
theorem IsEFRF.residuallyFinite {G : Type u} [Group G] (hG : IsEFRF G) :
    Group.ResiduallyFinite G := by
  refine residuallyFinite_of_forall_exists_finite_monoidHom.{u, 0} fun g hg ↦ ?_
  obtain ⟨n, φ, hφ, M, -, hspec⟩ := isEFRF_iff.mp hG
  obtain ⟨w, rfl⟩ := hφ g
  obtain ⟨hw, hsep⟩ := hspec w hg
  obtain ⟨ψ, hψ, -⟩ := hsep.exists_monoidHom hφ
  exact ⟨Equiv.Perm (Fin ((M w).get hw).1), inferInstance, inferInstance, ψ, hψ⟩

/-- Every `IsEFRFPlus` group is residually finite. -/
theorem IsEFRFPlus.residuallyFinite {G : Type u} [Group G] (hG : IsEFRFPlus G) :
    Group.ResiduallyFinite G :=
  hG.isEFRF.residuallyFinite

private lemma computable_pullbackPermTuple {m n : ℕ} (τ : FreeGroup (Fin m) →* FreeGroup (Fin n)) :
    Computable fun p : ℕ × (Fin n → List ℕ) ↦
      (p.1, fun i : Fin m ↦ (FreeGroup.evalPermList n p.1 p.2 (τ (FreeGroup.of i))).getD []) := by
  have hcoord : ∀ i : Fin m, Computable fun p : ℕ × (Fin n → List ℕ) ↦
      (FreeGroup.evalPermList n p.1 p.2 (τ (FreeGroup.of i))).getD [] := fun i ↦
    (Primrec.option_getD.to_comp.comp
      ((FreeGroup.computable_evalPermList n).comp
        (Computable.id.pair (Computable.const (τ (FreeGroup.of i)))))
      (Computable.const ([] : List ℕ))).of_eq fun p ↦ by
        simp [Option.getD]
  have hvec : Computable fun p : ℕ × (Fin n → List ℕ) ↦
      fun i : Fin m ↦ (FreeGroup.evalPermList n p.1 p.2 (τ (FreeGroup.of i))).getD [] :=
    (Primrec.vector_get'.to_comp.comp (Computable.vector_ofFn hcoord)).of_eq fun p ↦ by
      funext i; simp
  exact Computable.fst.pair hvec

private lemma isPermSeparator_pullback {G : Type u} [Group G] {m n : ℕ}
    {φ : FreeGroup (Fin m) →* G} {ψ : FreeGroup (Fin n) →* G}
    (τ : FreeGroup (Fin m) →* FreeGroup (Fin n)) (hcomm : ψ.comp τ = φ)
    {w : FreeGroup (Fin m)} {p : ℕ × (Fin n → List ℕ)} (hp : IsPermSeparator ψ (τ w) p) :
    IsPermSeparator φ w
      (p.1, fun i : Fin m ↦ (FreeGroup.evalPermList n p.1 p.2 (τ (FreeGroup.of i))).getD []) := by
  obtain ⟨σ, hσ, hker, hw⟩ := isPermSeparator_iff.mp hp
  let σ' : Fin m → Equiv.Perm (Fin p.1) := fun i ↦ FreeGroup.lift σ (τ (FreeGroup.of i))
  have hlift : FreeGroup.lift σ' = (FreeGroup.lift σ).comp τ := by ext i; simp [σ']
  refine isPermSeparator_iff.mpr ⟨σ', fun i ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · dsimp only
    rw [FreeGroup.evalPermList_eq_some hσ]
    exact Equiv.Perm.decodeFinList_encodeFinList (σ' i)
  · rw [MonoidHom.mem_ker, hlift, MonoidHom.comp_apply]
    apply MonoidHom.mem_ker.mp
    apply hker
    have hφu : ψ (τ u) = φ u := by
      rw [← hcomm, MonoidHom.comp_apply]
    rw [MonoidHom.mem_ker, hφu]
    exact MonoidHom.mem_ker.mp hu
  · simpa [hlift] using hw

/-- Generating-set invariance of `Group.IsEFRF`: `IsEFRF G` holds iff any fixed finite generating
surjection `φ : FreeGroup (Fin m) →* G` admits a partial computable permutation separator. -/
theorem isEFRF_iff_of_surjective {G : Type u} [Group G] {m : ℕ}
    {φ : FreeGroup (Fin m) →* G} (hφ : Function.Surjective φ) :
    IsEFRF G ↔ ∃ M : FreeGroup (Fin m) →. (ℕ × (Fin m → List ℕ)), Partrec M ∧
      ∀ w, φ w ≠ 1 → ∃ hw : (M w).Dom, IsPermSeparator φ w ((M w).get hw) := by
  refine ⟨fun hG ↦ ?_, fun ⟨M, hM, hspec⟩ ↦ isEFRF_iff.mpr ⟨m, φ, hφ, M, hM, hspec⟩⟩
  obtain ⟨n, ψ, hψ, M, hM, hspec⟩ := isEFRF_iff.mp hG
  obtain ⟨τ, hτ, hcomm⟩ := FreeGroup.exists_computable_monoidHom_comp_eq φ hψ
  let transform : ℕ × (Fin n → List ℕ) → ℕ × (Fin m → List ℕ) := fun p ↦
    (p.1, fun i : Fin m ↦ (FreeGroup.evalPermList n p.1 p.2 (τ (FreeGroup.of i))).getD [])
  let M' : FreeGroup (Fin m) →. (ℕ × (Fin m → List ℕ)) := fun w ↦ (M (τ w)).map transform
  have hM' : Partrec M' :=
    (hM.comp hτ).map ((computable_pullbackPermTuple τ).comp Computable.snd).to₂
  refine ⟨M', hM', fun w hw ↦ ?_⟩
  have hψτ : ψ (τ w) ≠ 1 := by simpa [← DFunLike.congr_fun hcomm w] using hw
  obtain ⟨hdom, hsep⟩ := hspec (τ w) hψτ
  have hmem' : transform ((M (τ w)).get hdom) ∈ M' w :=
    Part.mem_map transform (Part.get_mem hdom)
  have hdom' : (M' w).Dom := Part.dom_iff_mem.mpr ⟨_, hmem'⟩
  refine ⟨hdom', ?_⟩
  have hget : (M' w).get hdom' = transform ((M (τ w)).get hdom) :=
    (Part.get_eq_of_mem hmem' hdom').symm
  rw [hget]
  exact isPermSeparator_pullback τ hcomm hsep

/-- Generating-set invariance of `Group.IsEFRFPlus`: `IsEFRFPlus G` holds iff any fixed finite
generating surjection `φ : FreeGroup (Fin m) →* G` admits a partial computable permutation separator
halting precisely on `{w | φ w ≠ 1}`. -/
theorem isEFRFPlus_iff_of_surjective {G : Type u} [Group G] {m : ℕ}
    {φ : FreeGroup (Fin m) →* G} (hφ : Function.Surjective φ) :
    IsEFRFPlus G ↔ ∃ M : FreeGroup (Fin m) →. (ℕ × (Fin m → List ℕ)), Partrec M ∧
      ∀ w, (φ w ≠ 1 ↔ (M w).Dom) ∧ (∀ hw : (M w).Dom, IsPermSeparator φ w ((M w).get hw)) := by
  refine ⟨fun hG ↦ ?_, fun ⟨M, hM, hspec⟩ ↦ isEFRFPlus_iff.mpr ⟨m, φ, hφ, M, hM, hspec⟩⟩
  obtain ⟨n, ψ, hψ, M, hM, hspec⟩ := isEFRFPlus_iff.mp hG
  obtain ⟨τ, hτ, hcomm⟩ := FreeGroup.exists_computable_monoidHom_comp_eq φ hψ
  let transform : ℕ × (Fin n → List ℕ) → ℕ × (Fin m → List ℕ) := fun p ↦
    (p.1, fun i : Fin m ↦ (FreeGroup.evalPermList n p.1 p.2 (τ (FreeGroup.of i))).getD [])
  let M' : FreeGroup (Fin m) →. (ℕ × (Fin m → List ℕ)) := fun w ↦ (M (τ w)).map transform
  have hM' : Partrec M' :=
    (hM.comp hτ).map ((computable_pullbackPermTuple τ).comp Computable.snd).to₂
  refine ⟨M', hM', fun w ↦ ⟨?_, fun hdom' ↦ ?_⟩⟩
  · have hψτ : φ w ≠ 1 ↔ ψ (τ w) ≠ 1 := by simp [← DFunLike.congr_fun hcomm w]
    rw [hψτ, (hspec (τ w)).1]
    exact ⟨fun hd ↦ Part.dom_iff_mem.mpr ⟨_, Part.mem_map transform (Part.get_mem hd)⟩,
      fun hd ↦ by
        obtain ⟨p, hp, _⟩ := (Part.mem_map_iff transform).mp (Part.get_mem hd)
        exact Part.dom_iff_mem.mpr ⟨p, hp⟩⟩
  · obtain ⟨p, hp, hpeq⟩ := (Part.mem_map_iff transform).mp (Part.get_mem hdom')
    have hdom : (M (τ w)).Dom := Part.dom_iff_mem.mpr ⟨p, hp⟩
    have hpget : p = (M (τ w)).get hdom := (Part.get_eq_of_mem hp hdom).symm
    have hget : (M' w).get hdom' = transform ((M (τ w)).get hdom) := by
      rw [← hpeq, hpget]
    rw [hget]
    exact isPermSeparator_pullback τ hcomm ((hspec (τ w)).2 hdom)

end Group

/-- Effective residual finiteness (`Group.IsEFRF`) is invariant under multiplicative isomorphism
across universes. -/
theorem MulEquiv.isEFRF_iff {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    Group.IsEFRF G ↔ Group.IsEFRF H := by
  have hfwd : ∀ {A : Type u} {B : Type v} [Group A] [Group B] (f : A ≃* B),
      Group.IsEFRF A → Group.IsEFRF B := fun f hA ↦ by
    obtain ⟨n, φ, hφ, M, hM, hspec⟩ := Group.isEFRF_iff.mp hA
    refine Group.isEFRF_iff.mpr
      ⟨n, f.toMonoidHom.comp φ, f.surjective.comp hφ, M, hM, fun w hw ↦ ?_⟩
    have hφw : φ w ≠ 1 := fun h1 ↦ hw (by simp [h1])
    obtain ⟨hwdom, σ, hσ, hker, hlift⟩ := hspec w hφw
    refine ⟨hwdom, σ, hσ, fun u hu ↦ hker ?_, hlift⟩
    rw [MonoidHom.mem_ker]
    exact f.injective ((MonoidHom.mem_ker.mp hu).trans (map_one f).symm)
  have hbwd : ∀ {A : Type v} {B : Type u} [Group A] [Group B] (f : A ≃* B),
      Group.IsEFRF A → Group.IsEFRF B := fun f hA ↦ by
    obtain ⟨n, φ, hφ, M, hM, hspec⟩ := Group.isEFRF_iff.mp hA
    refine Group.isEFRF_iff.mpr
      ⟨n, f.toMonoidHom.comp φ, f.surjective.comp hφ, M, hM, fun w hw ↦ ?_⟩
    have hφw : φ w ≠ 1 := fun h1 ↦ hw (by simp [h1])
    obtain ⟨hwdom, σ, hσ, hker, hlift⟩ := hspec w hφw
    refine ⟨hwdom, σ, hσ, fun u hu ↦ hker ?_, hlift⟩
    rw [MonoidHom.mem_ker]
    exact f.injective ((MonoidHom.mem_ker.mp hu).trans (map_one f).symm)
  exact ⟨hfwd e, hbwd e.symm⟩

/-- `Group.IsEFRFPlus` is invariant under multiplicative isomorphism across universes. -/
theorem MulEquiv.isEFRFPlus_iff {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    Group.IsEFRFPlus G ↔ Group.IsEFRFPlus H := by
  have hfwd : ∀ {A : Type u} {B : Type v} [Group A] [Group B] (f : A ≃* B),
      Group.IsEFRFPlus A → Group.IsEFRFPlus B := fun f hA ↦ by
    obtain ⟨n, φ, hφ, M, hM, hspec⟩ := Group.isEFRFPlus_iff.mp hA
    refine Group.isEFRFPlus_iff.mpr
      ⟨n, f.toMonoidHom.comp φ, f.surjective.comp hφ, M, hM, fun w ↦ ⟨?_, fun hwdom ↦ ?_⟩⟩
    · have hiff : f (φ w) ≠ 1 ↔ φ w ≠ 1 := not_congr (map_eq_one_iff f f.injective)
      exact hiff.trans (hspec w).1
    · obtain ⟨σ, hσ, hker, hlift⟩ := (hspec w).2 hwdom
      refine ⟨σ, hσ, fun u hu ↦ hker ?_, hlift⟩
      rw [MonoidHom.mem_ker]
      exact f.injective ((MonoidHom.mem_ker.mp hu).trans (map_one f).symm)
  have hbwd : ∀ {A : Type v} {B : Type u} [Group A] [Group B] (f : A ≃* B),
      Group.IsEFRFPlus A → Group.IsEFRFPlus B := fun f hA ↦ by
    obtain ⟨n, φ, hφ, M, hM, hspec⟩ := Group.isEFRFPlus_iff.mp hA
    refine Group.isEFRFPlus_iff.mpr
      ⟨n, f.toMonoidHom.comp φ, f.surjective.comp hφ, M, hM, fun w ↦ ⟨?_, fun hwdom ↦ ?_⟩⟩
    · have hiff : f (φ w) ≠ 1 ↔ φ w ≠ 1 := not_congr (map_eq_one_iff f f.injective)
      exact hiff.trans (hspec w).1
    · obtain ⟨σ, hσ, hker, hlift⟩ := (hspec w).2 hwdom
      refine ⟨σ, hσ, fun u hu ↦ hker ?_, hlift⟩
      rw [MonoidHom.mem_ker]
      exact f.injective ((MonoidHom.mem_ker.mp hu).trans (map_one f).symm)
  exact ⟨hfwd e, hbwd e.symm⟩

/-! ### 3. Word Problem Solvability, Computable Separation, and Finitely Presented RF Groups -/

namespace Group

/-- In any `IsEFRFPlus` group `G`, non-triviality `w ↦ φ w ≠ 1` is computably enumerable along any
`φ : FreeGroup α →* G` over `[Finite α] [Primcodable α]`. -/
theorem IsEFRFPlus.rePred_ne_one {G α : Type*} [Group G] [Finite α] [Primcodable α]
    (hG : IsEFRFPlus G) (φ : FreeGroup α →* G) : REPred fun w ↦ φ w ≠ 1 := by
  obtain ⟨n, ψ, hψ, M, hM, hspec⟩ := isEFRFPlus_iff.mp hG
  have hre : REPred fun u : FreeGroup (Fin n) ↦ ψ u ≠ 1 :=
    hM.dom_re.of_eq fun u ↦ (hspec u).1.symm
  exact FreeGroup.rePred_comp_of_surjective φ hψ (p := (· ≠ 1)) hre

/-- **Computable Separating-Homomorphism Map (`lem:computable-homos`):** if `G` is `IsEFRFPlus`
and recursively presented, then for any surjective `φ : FreeGroup (Fin n) →* G`, there exists a
total computable map `F : FreeGroup (Fin n) → Option (ℕ × (Fin n → List ℕ))` returning `none` iff
`φ w = 1` and `some p` with `Group.IsPermSeparator φ w p` whenever `F w = some p`. -/
theorem IsEFRFPlus.exists_computable_separation_of_isRecursivelyPresented {G : Type u} [Group G]
    (hE : IsEFRFPlus G) (hR : IsRecursivelyPresented G) {n : ℕ}
    {φ : FreeGroup (Fin n) →* G} (hφ : Function.Surjective φ) :
    ∃ F : FreeGroup (Fin n) → Option (ℕ × (Fin n → List ℕ)), Computable F ∧
      (∀ w, F w = none ↔ φ w = 1) ∧ (∀ w p, F w = some p → IsPermSeparator φ w p) := by
  obtain ⟨M, hM, hspec⟩ := (isEFRFPlus_iff_of_surjective hφ).mp hE
  have hKer : REPred fun w : FreeGroup (Fin n) ↦ φ w = 1 :=
    ((isRecursivelyPresented_iff_rePred_ker hφ).mp hR).of_eq fun _ ↦ MonoidHom.mem_ker
  let f : FreeGroup (Fin n) →. Option (ℕ × (Fin n → List ℕ)) := fun w ↦ (M w).map Option.some
  let g : FreeGroup (Fin n) →. Option (ℕ × (Fin n → List ℕ)) :=
    fun w ↦ (Part.assert (φ w = 1) fun _ ↦ Part.some ()).map fun _ ↦ none
  have hf : Partrec f := Partrec.option_some_iff.mpr hM
  have hg : Partrec g := hKer.map (Computable.const (none : Option (ℕ × (Fin n → List ℕ)))).to₂
  have hdisj : ∀ (w : FreeGroup (Fin n)) (x : Option (ℕ × (Fin n → List ℕ))),
      x ∈ f w → ∀ y ∈ g w, x = y := by
    intro w x hx y hy
    have hdomf : (M w).Dom := by
      obtain ⟨_, hm, -⟩ := (Part.mem_map_iff Option.some).mp hx
      exact Part.dom_iff_mem.mpr ⟨_, hm⟩
    have h1 : φ w = 1 := by
      simp only [g, Part.mem_map_iff, Part.mem_assert_iff, Part.mem_some_iff] at hy
      obtain ⟨_, ⟨h1, _⟩, -⟩ := hy
      exact h1
    exact False.elim (((hspec w).1.mpr hdomf) h1)
  obtain ⟨k, hk, hmem⟩ := Partrec.merge hf hg hdisj
  have htot : ∀ w : FreeGroup (Fin n), (k w).Dom := fun w ↦ by
    by_cases h1 : φ w = 1
    · refine Part.dom_iff_mem.mpr ⟨none, (hmem w none).mpr (Or.inr ?_)⟩
      simp [g, h1]
    · have hdom : (M w).Dom := (hspec w).1.mp h1
      exact Part.dom_iff_mem.mpr ⟨some ((M w).get hdom),
        (hmem w _).mpr (Or.inl (Part.mem_map Option.some (Part.get_mem hdom)))⟩
  let F : FreeGroup (Fin n) → Option (ℕ × (Fin n → List ℕ)) := fun w ↦ (k w).get (htot w)
  have hF_comp : Computable F := hk.of_eq_tot fun w ↦ Part.get_mem (htot w)
  refine ⟨F, hF_comp, fun w ↦ ?_, fun w p hp ↦ ?_⟩
  · have hnone : F w = none ↔ none ∈ k w :=
      ⟨fun h ↦ h ▸ Part.get_mem (htot w), fun h ↦ Part.get_eq_of_mem h (htot w)⟩
    rw [hnone, hmem]
    simp only [f, g, Part.mem_map_iff, Option.some_ne_none, and_false, exists_false,
      Part.mem_assert_iff, Part.mem_some_iff, false_or]
    refine ⟨fun hmem ↦ ?_, fun h ↦ ?_⟩
    · rcases hmem with ⟨_, ⟨h, _⟩, _⟩
      exact h
    · refine ⟨(), ?_, trivial⟩
      simp [h]
  · have hsome : some p ∈ k w := hp ▸ Part.get_mem (htot w)
    rcases (hmem w (some p)).mp hsome with hmf | hmg
    · obtain ⟨p', hp', hpeq⟩ := (Part.mem_map_iff Option.some).mp hmf
      cases hpeq
      have hdom : (M w).Dom := Part.dom_iff_mem.mpr ⟨p, hp'⟩
      rw [← Part.get_eq_of_mem hp' hdom]
      exact (hspec w).2 hdom
    · simp only [g, Part.mem_map_iff, Part.mem_assert_iff, Part.mem_some_iff] at hmg
      obtain ⟨_, _, hnone⟩ := hmg
      cases hnone

/-- Every recursively presented `IsEFRFPlus` group has solvable word problem. -/
theorem IsEFRFPlus.hasSolvableWordProblem_of_isRecursivelyPresented {G : Type u} [Group G]
    (hE : IsEFRFPlus G) (hR : IsRecursivelyPresented G) : HasSolvableWordProblem G := by
  obtain ⟨n, φ, hφ, _⟩ := isEFRFPlus_iff.mp hE
  obtain ⟨F, hF, hnone, -⟩ := hE.exists_computable_separation_of_isRecursivelyPresented hR hφ
  exact ⟨n, φ, hφ,
    (hF.computablePred_eq (Computable.const none)).of_eq fun w ↦ hnone w⟩

private lemma residuallyFinite_of_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    [ResiduallyFinite G] (e : G ≃* H) : ResiduallyFinite H :=
  residuallyFinite_iff_forall_finiteIndexNormalSubgroup.mpr fun h hh ↦
    e.symm.injective <| (map_one e.symm).symm ▸
      eq_one_of_forall_finiteIndexNormalSubgroup (e.symm h) fun K ↦ hh (K.comap e.symm.toMonoidHom)

private noncomputable def permTestBool (n : ℕ) (RL : List (FreeGroup (Fin n)))
    (w : FreeGroup (Fin n)) (m : ℕ) : Bool :=
  match @Encodable.decode (ℕ × (Fin n → List ℕ)) Primcodable.toEncodable m with
  | none => false
  | some (k, f) =>
    @decide
      ((∀ i : Fin n, (Equiv.Perm.decodeFinList k (f i)).isSome) ∧
        (∀ r ∈ RL, FreeGroup.evalPermList n k f r = some (Equiv.Perm.idFinList k)) ∧
        FreeGroup.evalPermList n k f w ≠ some (Equiv.Perm.idFinList k))
      (Classical.propDecidable _)

private lemma primrec₂_permTestBool (n : ℕ) (RL : List (FreeGroup (Fin n))) :
    Primrec₂ (permTestBool n RL) := by
  have hvalid : PrimrecPred fun q : FreeGroup (Fin n) × (ℕ × (Fin n → List ℕ)) ↦
      ∀ i : Fin n, (Equiv.Perm.decodeFinList q.2.1 (q.2.2 i)).isSome := by
    have hrel : PrimrecRel fun (i : Fin n) (q : FreeGroup (Fin n) × (ℕ × (Fin n → List ℕ))) ↦
        (Equiv.Perm.decodeFinList q.2.1 (q.2.2 i)).isSome :=
      (Equiv.Perm.primrecPred_isSome_decodeFinList.comp
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
          (Primrec.fin_app.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
            Primrec.fst))).primrecRel
    exact ((PrimrecRel.forall_mem_list hrel).comp
      (Primrec.const (List.finRange n)) Primrec.id).of_eq fun _ ↦ by
        simp [Equiv.Perm.isSome_decodeFinList_iff]
  have hrels : PrimrecPred fun q : FreeGroup (Fin n) × (ℕ × (Fin n → List ℕ)) ↦
      ∀ r ∈ RL, FreeGroup.evalPermList n q.2.1 q.2.2 r = some (Equiv.Perm.idFinList q.2.1) := by
    have hrel : PrimrecRel fun (r : FreeGroup (Fin n))
        (q : FreeGroup (Fin n) × (ℕ × (Fin n → List ℕ))) ↦
        FreeGroup.evalPermList n q.2.1 q.2.2 r = some (Equiv.Perm.idFinList q.2.1) :=
      (Primrec.eq.comp
        ((FreeGroup.primrec_evalPermList n).comp
          ((Primrec.snd.comp Primrec.snd).pair Primrec.fst))
        (Primrec.option_some.comp (Equiv.Perm.primrec_idFinList.comp
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))).primrecRel
    exact (PrimrecRel.forall_mem_list hrel).comp (Primrec.const RL) Primrec.id
  have hne : PrimrecPred fun q : FreeGroup (Fin n) × (ℕ × (Fin n → List ℕ)) ↦
      FreeGroup.evalPermList n q.2.1 q.2.2 q.1 ≠ some (Equiv.Perm.idFinList q.2.1) :=
    (Primrec.eq.comp
      ((FreeGroup.primrec_evalPermList n).comp (Primrec.snd.pair Primrec.fst))
      (Primrec.option_some.comp (Equiv.Perm.primrec_idFinList.comp
        (Primrec.fst.comp Primrec.snd)))).not
  have hbranch : PrimrecPred fun q : FreeGroup (Fin n) × (ℕ × (Fin n → List ℕ)) ↦
      (∀ i : Fin n, (Equiv.Perm.decodeFinList q.2.1 (q.2.2 i)).isSome) ∧
        (∀ r ∈ RL, FreeGroup.evalPermList n q.2.1 q.2.2 r = some (Equiv.Perm.idFinList q.2.1)) ∧
        FreeGroup.evalPermList n q.2.1 q.2.2 q.1 ≠ some (Equiv.Perm.idFinList q.2.1) :=
    hvalid.and (hrels.and hne)
  obtain ⟨decP, hdecP⟩ := hbranch
  have hdec_comp : Primrec (@Encodable.decode (ℕ × (Fin n → List ℕ)) Primcodable.toEncodable) :=
    Primrec.decode
  let optF : FreeGroup (Fin n) × ℕ → Bool := fun q ↦
    Option.casesOn (@Encodable.decode (ℕ × (Fin n → List ℕ)) Primcodable.toEncodable q.2) false
      fun p ↦ @decide _ (decP (q.1, p))
  have hopt : Primrec optF :=
    Primrec.option_casesOn (hdec_comp.comp Primrec.snd) (Primrec.const false)
      (hdecP.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  refine hopt.to₂.of_eq fun w m ↦ ?_
  dsimp only [optF, permTestBool]
  cases @Encodable.decode (ℕ × (Fin n → List ℕ)) Primcodable.toEncodable m with
  | none => rfl
  | some p => exact congrArg (@decide _) (Subsingleton.elim _ _)

private lemma permTestBool_eq_true_iff {n : ℕ} {RL : List (FreeGroup (Fin n))}
    {R : Set (FreeGroup (Fin n))} (hRL_iff : ∀ r, r ∈ RL ↔ r ∈ R)
    (w : FreeGroup (Fin n)) (m : ℕ) :
    permTestBool n RL w m = true ↔ ∃ p : ℕ × (Fin n → List ℕ),
      @Encodable.decode (ℕ × (Fin n → List ℕ)) Primcodable.toEncodable m = some p ∧
        IsPermSeparator (PresentedGroup.mk R) w p := by
  dsimp only [permTestBool]
  cases hdec : @Encodable.decode (ℕ × (Fin n → List ℕ)) Primcodable.toEncodable m with
  | none => simp
  | some p =>
    rcases p with ⟨k, f⟩
    simp only [decide_eq_true_eq, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨hvalid, hrels, hw⟩
      have hσ : ∀ i : Fin n, ∃ τ, Equiv.Perm.decodeFinList k (f i) = some τ := fun i ↦
        Option.isSome_iff_exists.mp (hvalid i)
      choose σ hσ using hσ
      refine isPermSeparator_iff.mpr ⟨σ, hσ, ?_, ?_⟩
      · have hker_eq : (PresentedGroup.mk R).ker = Subgroup.normalClosure R :=
          QuotientGroup.ker_mk' _
        rw [hker_eq]
        refine Subgroup.normalClosure_le_normal fun r hr ↦ ?_
        change FreeGroup.lift σ r = 1
        exact (FreeGroup.evalPermList_eq_some_idFinList_iff hσ r).mp
          (hrels r ((hRL_iff r).mpr hr))
      · exact mt (FreeGroup.evalPermList_eq_some_idFinList_iff hσ w).mpr hw
    · intro hsep
      obtain ⟨σ, hσ, hker, hw⟩ := isPermSeparator_iff.mp hsep
      refine ⟨fun i ↦ by simp [hσ i], fun r hr ↦ ?_, ?_⟩
      · rw [FreeGroup.evalPermList_eq_some_idFinList_iff hσ r]
        exact MonoidHom.mem_ker.mp
          (hker (MonoidHom.mem_ker.mpr (PresentedGroup.one_of_mem ((hRL_iff r).mp hr))))
      · exact mt (FreeGroup.evalPermList_eq_some_idFinList_iff hσ w).mp hw

private lemma exists_permSeparator_of_residuallyFinite {n : ℕ} {R : Set (FreeGroup (Fin n))}
    (hRF : ResiduallyFinite (PresentedGroup R)) {w : FreeGroup (Fin n)}
    (hw : PresentedGroup.mk R w ≠ 1) :
    ∃ p : ℕ × (Fin n → List ℕ), IsPermSeparator (PresentedGroup.mk R) w p := by
  obtain ⟨K, hK⟩ := @exists_finiteIndexNormalSubgroup_notMem _ _ hRF (PresentedGroup.mk R w) hw
  let Q := PresentedGroup R ⧸ K.toSubgroup
  have hFinQ : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let eQ : Q ≃ Fin (Nat.card Q) := Finite.equivFin Q
  let cHom : Equiv.Perm Q →* Equiv.Perm (Fin (Nat.card Q)) :=
    { toFun := Equiv.permCongr eQ
      map_one' := by ext x; simp
      map_mul' := fun _ _ ↦ by ext x; simp }
  let ψ : PresentedGroup R →* Equiv.Perm (Fin (Nat.card Q)) :=
    (cHom.comp (MulAction.toPermHom Q Q)).comp (QuotientGroup.mk' K.toSubgroup)
  let σ : Fin n → Equiv.Perm (Fin (Nat.card Q)) := fun i ↦ ψ (PresentedGroup.of i)
  have hlift : FreeGroup.lift σ = ψ.comp (PresentedGroup.mk R) := by
    ext i; simp [σ, PresentedGroup.of]
  refine ⟨(Nat.card Q, fun i ↦ Equiv.Perm.encodeFinList (σ i)),
    isPermSeparator_iff.mpr ⟨σ, fun i ↦ Equiv.Perm.decodeFinList_encodeFinList (σ i),
      fun u hu ↦ ?_, fun h1 ↦ ?_⟩⟩
  · rw [MonoidHom.mem_ker, hlift, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hu, map_one]
  · rw [hlift, MonoidHom.comp_apply] at h1
    have hq : (QuotientGroup.mk' K.toSubgroup (PresentedGroup.mk R w)) = 1 := by
      have hperm : MulAction.toPerm (QuotientGroup.mk' K.toSubgroup (PresentedGroup.mk R w)) = 1 :=
        (Equiv.permCongr eQ).injective (by
          change cHom (MulAction.toPerm (QuotientGroup.mk' K.toSubgroup (PresentedGroup.mk R w))) =
            cHom 1
          rw [map_one]
          exact h1)
      have h1' : MulAction.toPerm (QuotientGroup.mk' K.toSubgroup (PresentedGroup.mk R w)) (1 : Q) =
          (1 : Equiv.Perm Q) (1 : Q) :=
        DFunLike.congr_fun hperm (1 : Q)
      change QuotientGroup.mk' K.toSubgroup (PresentedGroup.mk R w) * (1 : Q) = (1 : Q) at h1'
      simpa using h1'
    exact hK ((QuotientGroup.eq_one_iff _).mp hq)

/-- Every finitely presented residually finite group is `IsEFRFPlus`. -/
theorem isEFRFPlus_of_isFinitelyPresented_of_residuallyFinite (G : Type u) [Group G]
    [Group.IsFinitelyPresented G] [Group.ResiduallyFinite G] : IsEFRFPlus G := by
  classical
  obtain ⟨n, R, hRfin, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  have hRF : ResiduallyFinite (PresentedGroup R) := residuallyFinite_of_mulEquiv e
  refine (e.isEFRFPlus_iff).mpr ?_
  let RL : List (FreeGroup (Fin n)) := hRfin.toFinset.toList
  have hRL_iff : ∀ r, r ∈ RL ↔ r ∈ R := fun r ↦ by
    simp only [RL, Finset.mem_toList, Set.Finite.mem_toFinset]
  let test : FreeGroup (Fin n) → ℕ → Bool := permTestBool n RL
  have htest_prim : Primrec₂ test := primrec₂_permTestBool n RL
  have htest_iff := permTestBool_eq_true_iff hRL_iff
  let M : FreeGroup (Fin n) →. (ℕ × (Fin n → List ℕ)) := fun w ↦
    (Nat.rfind fun m ↦ Part.some (test w m)).bind fun m ↦
      Part.ofOption (@Encodable.decode (ℕ × (Fin n → List ℕ)) Primcodable.toEncodable m)
  have hdec_part : Partrec (fun m : ℕ ↦
      Part.ofOption (@Encodable.decode (ℕ × (Fin n → List ℕ)) Primcodable.toEncodable m)) :=
    (Computable.decode (α := ℕ × (Fin n → List ℕ))).ofOption
  have hM : Partrec M :=
    (Partrec.rfind htest_prim.to_comp.partrec₂).bind (hdec_part.comp Computable.snd).to₂
  refine isEFRFPlus_iff.mpr ⟨n, PresentedGroup.mk R, PresentedGroup.mk_surjective R, M, hM,
    fun w ↦ ⟨?_, fun hdom ↦ ?_⟩⟩
  · constructor
    · intro hw
      obtain ⟨p₀, hsep⟩ := exists_permSeparator_of_residuallyFinite hRF hw
      let m₀ : ℕ := @Encodable.encode (ℕ × (Fin n → List ℕ)) Primcodable.toEncodable p₀
      have hm₀ : test w m₀ = true :=
        (htest_iff w m₀).mpr ⟨p₀, @Encodable.encodek _ Primcodable.toEncodable p₀, hsep⟩
      have hrdom : (Nat.rfind fun m ↦ Part.some (test w m)).Dom :=
        Nat.rfind_dom.mpr ⟨m₀, by simp [hm₀], fun _ ↦ trivial⟩
      have hspec_m := Nat.rfind_spec (Part.get_mem hrdom)
      obtain ⟨p, hpdec, -⟩ := (htest_iff w _).mp (by simpa using hspec_m)
      refine Part.bind_dom.mpr ⟨hrdom, ?_⟩
      rw [hpdec]
      exact Part.some_dom p
    · intro hdom
      obtain ⟨m, hm, _⟩ := Part.mem_bind_iff.mp (Part.get_mem hdom)
      have htestm : test w m = true := by simpa using Nat.rfind_spec hm
      obtain ⟨p', -, hsep⟩ := (htest_iff w m).mp htestm
      exact hsep.map_ne_one
  · obtain ⟨m, hm, hp⟩ := Part.mem_bind_iff.mp (Part.get_mem hdom)
    have htestm : test w m = true := by simpa using Nat.rfind_spec hm
    obtain ⟨p', hpdec, hsep⟩ := (htest_iff w m).mp htestm
    have hpmem : (M w).get hdom ∈
        Part.ofOption (@Encodable.decode (ℕ × (Fin n → List ℕ)) Primcodable.toEncodable m) := hp
    rw [hpdec, Part.mem_ofOption, Option.mem_def, Option.some.injEq] at hpmem
    exact hpmem ▸ hsep

/-! ### 4. Residual Finiteness of Semidirect Products and Witnesses -/

/-- **Residual Finiteness of Semidirect Products**: if `N` is finitely generated and residually
finite, `Q` is residually finite, and `φ : Q →* MulAut N`, then the semidirect product `N ⋊[φ] Q`
is residually finite. -/
theorem ResiduallyFinite.semidirectProduct {N Q : Type*} [Group N] [Group Q]
    [Group.FG N] [Group.ResiduallyFinite N] [Group.ResiduallyFinite Q]
    (φ : Q →* MulAut N) : Group.ResiduallyFinite (N ⋊[φ] Q) := by
  refine residuallyFinite_iff_exists_finiteIndex.mpr fun x hx ↦ ?_
  by_cases hq : x.right = 1
  · have hn : x.left ≠ 1 := fun h1 ↦ hx (SemidirectProduct.ext h1 hq)
    obtain ⟨K, hKn⟩ := exists_finiteIndexNormalSubgroup_notMem x.left hn
    let Q₀ := N ⧸ K.toSubgroup
    have : Finite Q₀ := Subgroup.finite_quotient_of_finiteIndex
    have : Monoid.FG N := Group.fg_iff_monoid_fg.mp inferInstance
    let M : Subgroup N := ⨅ f : N →* Equiv.Perm Q₀, f.ker
    have hM_norm : M.Normal := Subgroup.normal_iInf_normal fun f ↦ inferInstance
    have hM_fi : M.FiniteIndex :=
      Subgroup.finiteIndex_iInf (f := fun f : N →* Equiv.Perm Q₀ ↦ f.ker)
        fun f ↦ Subgroup.finiteIndex_ker f
    have hM_char : M.Characteristic := by
      rw [Subgroup.characteristic_iff_le_comap]
      intro α
      rw [Subgroup.comap_iInf]
      refine le_iInf fun f ↦ ?_
      have heq : (f.ker).comap α.toMonoidHom = (f.comp α.toMonoidHom).ker := by
        ext y; rfl
      rw [heq]
      exact iInf_le (fun g : N →* Equiv.Perm Q₀ ↦ g.ker) (f.comp α.toMonoidHom)
    have hM_le_K : M ≤ K.toSubgroup := by
      let f₀ : N →* Equiv.Perm Q₀ :=
        (MulAction.toPermHom Q₀ Q₀).comp (QuotientGroup.mk' K.toSubgroup)
      have hf₀_ker : f₀.ker = K.toSubgroup := by
        ext y
        simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, f₀]
        constructor
        · intro hy
          have h1 : MulAction.toPerm (QuotientGroup.mk' K.toSubgroup y) (1 : Q₀) = 1 :=
            DFunLike.congr_fun hy (1 : Q₀)
          rw [MulAction.toPerm_apply, smul_eq_mul, mul_one] at h1
          exact (QuotientGroup.eq_one_iff _).mp h1
        · intro hy
          have h1 : (QuotientGroup.mk' K.toSubgroup y : Q₀) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr hy
          rw [h1, map_one]
      exact hf₀_ker ▸ iInf_le (fun f : N →* Equiv.Perm Q₀ ↦ f.ker) f₀
    let Nbar := N ⧸ M
    have : Finite Nbar := Subgroup.finite_quotient_of_finiteIndex
    have : Finite (MulAut Nbar) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    let α : Q →* MulAut Nbar := (MulAut.mapQuotient M).comp φ
    let KQ : Subgroup Q := α.ker
    have : KQ.FiniteIndex := Subgroup.finiteIndex_ker α
    let Qbar := Q ⧸ KQ
    have : Finite Qbar := Subgroup.finite_quotient_of_finiteIndex
    let φbar : Qbar →* MulAut Nbar := QuotientGroup.lift KQ α le_rfl
    let F : N ⋊[φ] Q →* Nbar ⋊[φbar] Qbar :=
      SemidirectProduct.map (QuotientGroup.mk' M) (QuotientGroup.mk' KQ) fun q ↦ by
        ext z
        change QuotientGroup.mk' M (φ q z) =
          φbar (QuotientGroup.mk' KQ q) (QuotientGroup.mk' M z)
        have h1 : φbar (QuotientGroup.mk' KQ q) = α q := rfl
        have h2 : α q = MulAut.mapQuotient M (φ q) := rfl
        rw [h1, h2]
        exact (MulAut.mapQuotient_mk M (φ q) z).symm
    have : Finite (Nbar ⋊[φbar] Qbar) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
    refine ⟨F.ker, Subgroup.finiteIndex_ker F, fun hmem ↦ hKn (hM_le_K ?_)⟩
    have hleft : (F x).left = 1 := congrArg SemidirectProduct.left (MonoidHom.mem_ker.mp hmem)
    rw [SemidirectProduct.map_left, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hleft
    exact hleft
  · obtain ⟨KQ, hKQ⟩ := exists_finiteIndexNormalSubgroup_notMem x.right hq
    let F : N ⋊[φ] Q →* Q ⧸ KQ.toSubgroup :=
      (QuotientGroup.mk' KQ.toSubgroup).comp SemidirectProduct.rightHom
    have : Finite (Q ⧸ KQ.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    refine ⟨F.ker, Subgroup.finiteIndex_ker F, fun hmem ↦ hKQ ?_⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, SemidirectProduct.rightHom_eq_right,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmem
    exact hmem

private lemma residuallyFinite_multiplicative_int :
    Group.ResiduallyFinite (Multiplicative ℤ) := by
  refine residuallyFinite_of_forall_exists_finite_monoidHom.{0} fun g hg ↦ ?_
  let n : ℤ := Multiplicative.toAdd g
  have hn : n ≠ 0 := fun h0 ↦ hg (Multiplicative.toAdd.injective h0)
  let M : ℕ := n.natAbs + 1
  have : NeZero M := ⟨Nat.succ_ne_zero _⟩
  let f : Multiplicative ℤ →* Multiplicative (ZMod M) :=
    AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod M))
  refine ⟨Multiplicative (ZMod M), inferInstance, inferInstance, f, fun h1 ↦ ?_⟩
  have hcast : (n : ZMod M) = 0 := Multiplicative.ofAdd.injective h1
  have hdvd : (M : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n M).mp hcast
  have hle : M ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hdvd)
  omega

/-- Positive witness: the nontrivial infinite cyclic group `Multiplicative ℤ` is `IsEFRFPlus`. -/
theorem isEFRFPlus_multiplicative_int : IsEFRFPlus (Multiplicative ℤ) :=
  have : ResiduallyFinite (Multiplicative ℤ) := residuallyFinite_multiplicative_int
  isEFRFPlus_of_isFinitelyPresented_of_residuallyFinite (Multiplicative ℤ)

private lemma not_residuallyFinite_multiplicative_rat :
    ¬ ResiduallyFinite (Multiplicative ℚ) := by
  intro _
  obtain ⟨N, hxN⟩ :=
    exists_finiteIndexNormalSubgroup_notMem (Multiplicative.ofAdd (1 : ℚ)) (by simp)
  have : Finite (Multiplicative ℚ ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  let m : ℕ := N.toSubgroup.index
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.toSubgroup.index_ne_zero
  let y : Multiplicative ℚ := Multiplicative.ofAdd ((1 : ℚ) / m)
  have hym : y ^ m = Multiplicative.ofAdd (1 : ℚ) := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one_div_cancel hm0]
  have hqpow : ((y : Multiplicative ℚ ⧸ N.toSubgroup) ^ m) = 1 := by
    rw [show m = Nat.card (Multiplicative ℚ ⧸ N.toSubgroup) from N.toSubgroup.index_eq_card]
    exact pow_card_eq_one'
  exact hxN (by rw [← hym, ← FiniteIndexNormalSubgroup.mem_toSubgroup_iff,
    ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hqpow])

/-- Negative witness: the divisible group `Multiplicative ℚ` is not residually finite and hence
not `IsEFRF`. -/
theorem not_isEFRF_multiplicative_rat : ¬ IsEFRF (Multiplicative ℚ) :=
  fun h ↦ not_residuallyFinite_multiplicative_rat h.residuallyFinite

/-- Negative witness: `FreeGroup ℕ` is a computable group yet is not finitely generated and hence
not `IsEFRF`. -/
theorem not_isEFRF_freeGroup_nat : ¬ IsEFRF (FreeGroup ℕ) := fun h ↦
  have : Group.FG (FreeGroup ℕ) := h.fg
  not_hasSolvableWordProblem_freeGroup_nat hasSolvableWordProblem_of_isComputableGroup

/-- Any recursively presented group with unsolvable word problem fails `IsEFRFPlus`. -/
theorem not_isEFRFPlus_of_isRecursivelyPresented_not_hasSolvableWordProblem
    {G : Type u} [Group G] (hR : IsRecursivelyPresented G) (hWP : ¬ HasSolvableWordProblem G) :
    ¬ IsEFRFPlus G :=
  fun hE ↦ hWP (hE.hasSolvableWordProblem_of_isRecursivelyPresented hR)

/-- Any finitely presented group with unsolvable word problem is not residually finite. -/
theorem not_residuallyFinite_of_isFinitelyPresented_not_hasSolvableWordProblem
    {G : Type u} [Group G] [Group.IsFinitelyPresented G] (hWP : ¬ HasSolvableWordProblem G) :
    ¬ ResiduallyFinite G := fun _ ↦
  hWP ((isEFRFPlus_of_isFinitelyPresented_of_residuallyFinite
    G).hasSolvableWordProblem_of_isRecursivelyPresented
    IsFinitelyPresented.isRecursivelyPresented)

/-- Boone--Novikov sharpness witness: there exists a nontrivial finitely presented group that is
neither `IsEFRFPlus` nor residually finite. -/
theorem exists_isFinitelyPresented_not_isEFRFPlus :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (_ : Group.IsFinitelyPresented G),
      ¬ IsEFRFPlus G ∧ ¬ ResiduallyFinite G := by
  obtain ⟨m, R, hRfin, hnt, hunsolv, -⟩ :=
    PresentedGroup.exists_finite_presentation_isManyOneComplete_wordProblem
  have : Finite R := hRfin.to_subtype
  have hWP : ¬ HasSolvableWordProblem (PresentedGroup R) :=
    mt hasSolvableWordProblem_presentedGroup_iff.mp hunsolv
  exact ⟨PresentedGroup R, inferInstance, hnt, inferInstance,
    not_isEFRFPlus_of_isRecursivelyPresented_not_hasSolvableWordProblem
      IsFinitelyPresented.isRecursivelyPresented hWP,
    not_residuallyFinite_of_isFinitelyPresented_not_hasSolvableWordProblem hWP⟩

end Group

end

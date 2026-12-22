module

public import PaperLib.LinearAlgebra.End.LocallyFinite
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import TauCeti.LinearAlgebra.End.LocallyNilpotent

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Locally Nilpotent Sets of Endomorphisms and Separation Witnesses

Given a module $V$ over a semiring or commutative ring $R$, a subset
$\Delta \subseteq \mathrm{End}_R(V)$ is *locally nilpotent* (`Module.End.IsLocallyNilpotentSet`) if
for every $x \in V$ and every infinite sequence $(D_i)_{i \in \mathbb{N}}$ in $\Delta$, some
$(D_{n-1} \circ \cdots \circ D_0)(x)$ vanishes, and *uniformly locally nilpotent*
(`Module.End.IsUniformlyLocallyNilpotentSet`) if every $x \in V$ is annihilated by all words in
$\Delta$ of some uniform positive length. By König's lemma, these two properties coincide on finite
sets (`Module.End.IsLocallyNilpotentSet.isUniformlyLocallyNilpotentSet_of_finite`), implying that
every locally nilpotent set is weakly locally finite and every finitely generated locally nilpotent
Lie subalgebra is locally finite.

We also supply explicit separation witnesses showing that:
- two locally finite involutions on $\mathbb{Q}^{(\mathbb{N})}$ need not have locally finite union,
  sum, or commutator (`Module.End.not_isLocallyFiniteSet_involutionsPair`), and
- the nilpotent block family on $\mathbb{Q}^{(\mathbb{N} \times \mathbb{N})}$ is locally nilpotent
  and weakly locally finite, yet neither uniformly locally nilpotent nor locally finite.

## Main declarations

- `Module.End.prefixWord`, `Module.End.IsLocallyNilpotentSet`,
  `Module.End.IsUniformlyLocallyNilpotentSet`,
  `Module.End.isUniformlyLocallyNilpotentSet_iff_iSup_wordKer_eq_top`: prefix word products,
  locally nilpotent and uniformly locally nilpotent endomorphism sets, and exhaustion by
  `Module.End.wordKer`.
- `Module.End.IsLocallyNilpotentSet.isUniformlyLocallyNilpotentSet_of_finite`,
  `Module.End.IsUniformlyLocallyNilpotentSet.isLocallyFiniteSet_of_finite`,
  `Module.End.IsLocallyNilpotentSet.isLocallyFiniteSet_of_finite`,
  `Module.End.IsLocallyNilpotentSet.isWeaklyLocallyFiniteSet`,
  `Module.End.IsLocallyNilpotentSet.isLocallyFiniteSet_lieSpan_of_finite`:
  König/Daigle uniformity theorem and local finiteness of finitely generated locally nilpotent
  Lie subalgebras.
- `Module.End.not_isLocallyFiniteSet_involutionsPair`, `Module.End.nilBlockOp`,
  `Module.End.isLocallyNilpotentSet_nilBlockOp`, `Module.End.isWeaklyLocallyFiniteSet_nilBlockOp`,
  `Module.End.not_isUniformlyLocallyNilpotentSet_nilBlockOp`,
  `Module.End.not_isLocallyFiniteSet_nilBlockOp`:
  explicit separation witnesses distinguishing local finiteness, weak local finiteness, local
  nilpotency, and uniform local nilpotency.

## References

* Michael Chitayat, Daniel Daigle, Andriy Regeta, *Locally finite sets of derivations*,
  arXiv:2606.08677 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Module.End

/-! ### 1. Locally nilpotent and uniformly locally nilpotent sets (König's lemma) -/

section LocallyNilpotent

/-- Reversed prefix word `[D (n - 1), ..., D 0]` so that `(prefixWord D n).prod x` evaluates to
$(D_{n-1} \circ \cdots \circ D_0)(x)$. -/
@[expose] def prefixWord {α : Type*} (D : ℕ → α) : ℕ → List α
  | 0 => []
  | n + 1 => D n :: prefixWord D n

/-- Explicit definitional unfolding of `Module.End.prefixWord` at `0`. -/
@[simp]
theorem prefixWord_zero {α : Type*} (D : ℕ → α) : prefixWord D 0 = [] :=
  rfl

/-- Explicit definitional unfolding of `Module.End.prefixWord` at `n + 1`. -/
@[simp]
theorem prefixWord_succ {α : Type*} (D : ℕ → α) (n : ℕ) :
    prefixWord D (n + 1) = D n :: prefixWord D n :=
  rfl

/-- Length of `Module.End.prefixWord D n`. -/
@[simp]
theorem length_prefixWord {α : Type*} (D : ℕ → α) (n : ℕ) : (prefixWord D n).length = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Membership criterion for `Module.End.prefixWord D n`. -/
theorem mem_prefixWord_iff {α : Type*} {D : ℕ → α} {n : ℕ} {a : α} :
    a ∈ prefixWord D n ↔ ∃ i < n, D i = a := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [prefixWord_succ, List.mem_cons, ih, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n, Or.inr rfl, rfl⟩
      · exact ⟨i, Or.inl hi, rfl⟩
    · rintro ⟨i, hi | rfl, rfl⟩
      · exact Or.inr ⟨i, hi, rfl⟩
      · exact Or.inl rfl

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- A subset $\Delta \subseteq \mathrm{End}_R(V)$ is *locally nilpotent*
(`IsLocallyNilpotentSet Δ`) if for every $x \in V$ and every infinite sequence
$D : \mathbb{N} \to \Delta$, some positive prefix $(D_{n-1} \circ \cdots \circ D_0)(x)$ vanishes.
-/
def IsLocallyNilpotentSet (Δ : Set (End R V)) : Prop :=
  ∀ (x : V) (D : ℕ → End R V), (∀ i, D i ∈ Δ) → ∃ n > 0, (prefixWord D n).prod x = 0

/-- Explicit definitional unfolding of `Module.End.IsLocallyNilpotentSet`. -/
theorem isLocallyNilpotentSet_def (Δ : Set (End R V)) :
    IsLocallyNilpotentSet Δ ↔
      ∀ (x : V) (D : ℕ → End R V), (∀ i, D i ∈ Δ) → ∃ n > 0, (prefixWord D n).prod x = 0 :=
  Iff.rfl

/-- Characterization of `Module.End.IsLocallyNilpotentSet`. -/
@[grind =]
theorem isLocallyNilpotentSet_iff {Δ : Set (End R V)} :
    IsLocallyNilpotentSet Δ ↔
      ∀ (x : V) (D : ℕ → End R V), (∀ i, D i ∈ Δ) → ∃ n > 0, (prefixWord D n).prod x = 0 :=
  Iff.rfl

/-- A subset $\Delta \subseteq \mathrm{End}_R(V)$ is *uniformly locally nilpotent*
(`IsUniformlyLocallyNilpotentSet Δ`) if for every $x \in V$ there exists $n > 0$ such that every
word of length $n$ in $\Delta$ annihilates $x$. -/
def IsUniformlyLocallyNilpotentSet (Δ : Set (End R V)) : Prop :=
  ∀ x : V, ∃ n > 0, ∀ w : List (End R V), (∀ F ∈ w, F ∈ Δ) → w.length = n → w.prod x = 0

/-- Explicit definitional unfolding of `Module.End.IsUniformlyLocallyNilpotentSet`. -/
theorem isUniformlyLocallyNilpotentSet_def (Δ : Set (End R V)) :
    IsUniformlyLocallyNilpotentSet Δ ↔
      ∀ x : V, ∃ n > 0, ∀ w : List (End R V), (∀ F ∈ w, F ∈ Δ) → w.length = n → w.prod x = 0 :=
  Iff.rfl

/-- Characterization of `Module.End.IsUniformlyLocallyNilpotentSet`. -/
@[grind =]
theorem isUniformlyLocallyNilpotentSet_iff {Δ : Set (End R V)} :
    IsUniformlyLocallyNilpotentSet Δ ↔
      ∀ x : V, ∃ n > 0, ∀ w : List (End R V), (∀ F ∈ w, F ∈ Δ) → w.length = n → w.prod x = 0 :=
  Iff.rfl

/-- The empty set of endomorphisms is locally nilpotent. -/
@[simp]
theorem isLocallyNilpotentSet_empty : IsLocallyNilpotentSet (∅ : Set (End R V)) :=
  fun _ _ hD ↦ (hD 0).elim

/-- The empty set of endomorphisms is uniformly locally nilpotent. -/
@[simp]
theorem isUniformlyLocallyNilpotentSet_empty :
    IsUniformlyLocallyNilpotentSet (∅ : Set (End R V)) := fun _ ↦
  ⟨1, Nat.one_pos, fun w hw hlen ↦ by
    cases w with
    | nil => simp at hlen
    | cons F _ => exact False.elim (hw F (by simp))⟩

/-- Every subset of a locally nilpotent set is locally nilpotent. -/
theorem IsLocallyNilpotentSet.mono {Δ₁ Δ₂ : Set (End R V)} (h : IsLocallyNilpotentSet Δ₂)
    (hsub : Δ₁ ⊆ Δ₂) : IsLocallyNilpotentSet Δ₁ :=
  fun x D hD ↦ h x D fun i ↦ hsub (hD i)

/-- Every subset of a uniformly locally nilpotent set is uniformly locally nilpotent. -/
theorem IsUniformlyLocallyNilpotentSet.mono {Δ₁ Δ₂ : Set (End R V)}
    (h : IsUniformlyLocallyNilpotentSet Δ₂) (hsub : Δ₁ ⊆ Δ₂) :
    IsUniformlyLocallyNilpotentSet Δ₁ := fun x ↦
  let ⟨n, hn, hw⟩ := h x
  ⟨n, hn, fun w hwin hlen ↦ hw w (fun F hF ↦ hsub (hwin F hF)) hlen⟩

/-- Every uniformly locally nilpotent set is locally nilpotent. -/
theorem IsUniformlyLocallyNilpotentSet.isLocallyNilpotentSet {Δ : Set (End R V)}
    (h : IsUniformlyLocallyNilpotentSet Δ) : IsLocallyNilpotentSet Δ := by
  intro x D hD
  obtain ⟨n, hn, hw⟩ := h x
  exact ⟨n, hn, hw (prefixWord D n) (fun _ hF ↦ by
    obtain ⟨i, _, rfl⟩ := mem_prefixWord_iff.mp hF
    exact hD i) (length_prefixWord D n)⟩

/-- Uniform local nilpotency of $\Delta$ is equivalent to exhaustion of $V$ by `Module.End.wordKer`
on the subtype $\Delta$. -/
theorem isUniformlyLocallyNilpotentSet_iff_iSup_wordKer_eq_top {Δ : Set (End R V)} :
    IsUniformlyLocallyNilpotentSet Δ ↔ ⨆ d, wordKer (Subtype.val : Δ → End R V) d = ⊤ := by
  rw [iSup_wordKer_eq_top_iff]
  constructor
  · intro h x
    obtain ⟨n, _, hw⟩ := h x
    refine ⟨n, (mem_wordKer_iff (Subtype.val : Δ → End R V)).mpr fun w hlen ↦ ?_⟩
    exact hw (w.map Subtype.val) (fun F hF ↦ by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hF
      exact a.property) (by simpa using hlen)
  · intro h x
    obtain ⟨d, hd⟩ := h x
    have hdpos : x ∈ wordKer (Subtype.val : Δ → End R V) (max d 1) :=
      monotone_wordKer _ (le_max_left d 1) hd
    refine ⟨max d 1, by positivity, fun w hw hlen ↦ ?_⟩
    let w' : List Δ := w.pmap (fun F hF ↦ ⟨F, hF⟩) hw
    have hmap : w'.map Subtype.val = w := by simp [w', List.map_pmap]
    have hlen' : w'.length = max d 1 := by simp [w', hlen]
    simpa [hmap] using (mem_wordKer_iff (Subtype.val : Δ → End R V)).mp hdpos w' hlen'

/-- König/Daigle lemma: every finite locally nilpotent set of endomorphisms is uniformly locally
nilpotent. -/
theorem IsLocallyNilpotentSet.isUniformlyLocallyNilpotentSet_of_finite {Δ : Set (End R V)}
    (hfin : Δ.Finite) (hln : IsLocallyNilpotentSet Δ) : IsUniformlyLocallyNilpotentSet Δ := by
  classical
  by_contra hnot
  rw [isUniformlyLocallyNilpotentSet_iff] at hnot
  push Not at hnot
  obtain ⟨x, hx⟩ := hnot
  let G : Finset (End R V) := hfin.toFinset
  let Good : List (End R V) → Prop := fun w ↦
    (∀ F ∈ w, F ∈ Δ) ∧
      ∀ k : ℕ, ∃ u : List (End R V), (∀ F ∈ u, F ∈ Δ) ∧ u.length = k ∧ (u ++ w).prod x ≠ 0
  have hGood_nil : Good [] := by
    refine ⟨by simp, fun k ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨[], by simp, rfl, ?_⟩
      obtain ⟨w, -, -, hne⟩ := hx 1 Nat.one_pos
      intro hx0
      rw [List.nil_append, List.prod_nil, one_apply_eq_self] at hx0
      exact hne (by rw [hx0, map_zero])
    · obtain ⟨u, huΔ, hulen, hune⟩ := hx k hk
      exact ⟨u, huΔ, hulen, by simpa using hune⟩
  have hGood_step : ∀ w : List (End R V), Good w → ∃ F ∈ Δ, Good (F :: w) := by
    intro w hw
    choose u_witness hu_witness using fun m : ℕ ↦ hw.2 (m + 1)
    let lastOf : ℕ → G := fun m ↦
      have hne : u_witness m ≠ [] := fun hnil ↦ by
        have hlen := (hu_witness m).2.1
        rw [hnil] at hlen
        simp at hlen
      ⟨(u_witness m).getLast hne,
        hfin.mem_toFinset.mpr ((hu_witness m).1 _ (List.getLast_mem hne))⟩
    obtain ⟨⟨F, hFG⟩, hinf⟩ := Finite.exists_infinite_fiber lastOf
    have hFΔ : F ∈ Δ := hfin.mem_toFinset.mp hFG
    refine ⟨F, hFΔ, fun E hE ↦ ?_, fun k ↦ ?_⟩
    · rcases List.mem_cons.mp hE with rfl | hEw
      · exact hFΔ
      · exact hw.1 E hEw
    · obtain ⟨m, hm_eq, hm_gt⟩ :=
        (Set.infinite_iff_exists_gt (s := lastOf ⁻¹' {⟨F, hFG⟩})).mp
          (Set.infinite_coe_iff.mp hinf) k
      let u := u_witness m
      have hu_prop := hu_witness m
      have hne : u ≠ [] := fun hnil ↦ by
        have hlen : u.length = m + 1 := hu_prop.2.1
        rw [hnil] at hlen
        simp at hlen
      have hlast : u.getLast hne = F := congrArg Subtype.val hm_eq
      let u' := u.dropLast
      have hu_eq : u' ++ [F] = u := by
        rw [← hlast]
        exact List.dropLast_append_getLast hne
      have hu'_len : u'.length = m := by
        have hlen := hu_prop.2.1
        rw [List.length_dropLast, hlen]
        simp
      have hu'_mem : ∀ E ∈ u', E ∈ Δ := fun E hE ↦ hu_prop.1 E (List.mem_of_mem_dropLast hE)
      let v₁ := u'.take (m - k)
      let v₂ := u'.drop (m - k)
      have hv_split : v₁ ++ v₂ = u' := List.take_append_drop (m - k) u'
      have hv₂_len : v₂.length = k := by
        rw [List.length_drop, hu'_len]
        omega
      have hv₂_mem : ∀ E ∈ v₂, E ∈ Δ := fun E hE ↦ hu'_mem E (List.mem_of_mem_drop hE)
      refine ⟨v₂, hv₂_mem, hv₂_len, ?_⟩
      intro hzero
      apply hu_prop.2.2
      have hprod : (u ++ w).prod x = v₁.prod ((v₂ ++ (F :: w)).prod x) := by
        rw [← hu_eq, List.append_assoc, List.cons_append, List.nil_append, ← hv_split,
          List.append_assoc, List.prod_append, mul_apply_eq_comp]
      rw [hprod, hzero, map_zero]
  let seq : ℕ → Σ' w : List (End R V), Good w := Nat.rec ⟨[], hGood_nil⟩ fun _ prev ↦
    let F := Classical.choose (hGood_step prev.1 prev.2)
    have hF := Classical.choose_spec (hGood_step prev.1 prev.2)
    ⟨F :: prev.1, hF.2⟩
  let D : ℕ → End R V := fun n ↦ Classical.choose (hGood_step (seq n).1 (seq n).2)
  have hprefix : ∀ n : ℕ, (seq n).1 = prefixWord D n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [prefixWord_succ, ← ih]
      rfl
  have hDmem : ∀ n : ℕ, D n ∈ Δ := fun n ↦
    (Classical.choose_spec (hGood_step (seq n).1 (seq n).2)).1
  obtain ⟨n, hn_pos, hnil⟩ := hln x D hDmem
  have hne : (prefixWord D n).prod x ≠ 0 := by
    have hgood := (seq n).2
    rw [hprefix n] at hgood
    simpa using hgood.2 0
  exact hne hnil

/-- Every finite uniformly locally nilpotent set of endomorphisms is locally finite. -/
theorem IsUniformlyLocallyNilpotentSet.isLocallyFiniteSet_of_finite {Δ : Set (End R V)}
    (hfin : Δ.Finite) (huln : IsUniformlyLocallyNilpotentSet Δ) : IsLocallyFiniteSet Δ := by
  classical
  rw [isLocallyFiniteSet_iff]
  intro x
  obtain ⟨n, hn, hw⟩ := huln x
  let G : Finset (End R V) := hfin.toFinset
  let gen : (Σ i : Fin n, Fin i.val → G) → V := fun ⟨_, f⟩ ↦
    (List.ofFn fun j ↦ (f j : End R V)).prod x
  let U : Submodule R V := Submodule.span R (Set.range gen)
  have hUFG : U.FG := Submodule.fg_span (Set.finite_range gen)
  have hxU : x ∈ U := by
    refine Submodule.subset_span ⟨⟨⟨0, hn⟩, Fin.elim0⟩, ?_⟩
    simp [gen]
  have hUinv : ∀ F ∈ Δ, ∀ u ∈ U, F u ∈ U := by
    intro F hF u hu
    have hFG : F ∈ G := hfin.mem_toFinset.mpr hF
    induction hu using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨⟨⟨i, hi⟩, f⟩, rfl⟩ := hy
      by_cases hi1 : i + 1 < n
      · let f' : Fin (i + 1) → G := Fin.cons ⟨F, hFG⟩ f
        refine Submodule.subset_span ⟨⟨⟨i + 1, hi1⟩, f'⟩, ?_⟩
        dsimp only [gen, f']
        rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp]
        simp
      · have hlen : i + 1 = n := by omega
        let w : List (End R V) := F :: List.ofFn fun j ↦ (f j : End R V)
        have hwmem : ∀ E ∈ w, E ∈ Δ := by
          intro E hE
          rcases List.mem_cons.mp hE with rfl | hEf
          · exact hF
          · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hEf
            exact hfin.mem_toFinset.mp (f j).property
        have hwlen : w.length = n := by simp [w, hlen]
        have hzero : F ((List.ofFn fun j ↦ (f j : End R V)).prod x) = 0 := by
          simpa [w, mul_apply_eq_comp] using hw w hwmem hwlen
        rw [hzero]
        exact U.zero_mem
    | zero => rw [map_zero]; exact U.zero_mem
    | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact U.add_mem ih₁ ih₂
    | smul r _ _ ih => rw [map_smul]; exact U.smul_mem r ih
  exact ⟨U, hUFG, hxU, hUinv⟩

/-- Every finite locally nilpotent set of endomorphisms is locally finite. -/
theorem IsLocallyNilpotentSet.isLocallyFiniteSet_of_finite {Δ : Set (End R V)}
    (hfin : Δ.Finite) (hln : IsLocallyNilpotentSet Δ) : IsLocallyFiniteSet Δ :=
  (hln.isUniformlyLocallyNilpotentSet_of_finite hfin).isLocallyFiniteSet_of_finite hfin

/-- Every locally nilpotent set of endomorphisms is weakly locally finite. -/
theorem IsLocallyNilpotentSet.isWeaklyLocallyFiniteSet {Δ : Set (End R V)}
    (hln : IsLocallyNilpotentSet Δ) : IsWeaklyLocallyFiniteSet Δ :=
  (isWeaklyLocallyFiniteSet_def Δ).mpr fun _ hSfin hSsub ↦
    (hln.mono hSsub).isLocallyFiniteSet_of_finite hSfin

end LocallyNilpotent

section LocallyNilpotentLie

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- A finitely generated locally nilpotent Lie subalgebra of $\mathrm{End}_R(V)$ is locally
finite. -/
theorem IsLocallyNilpotentSet.isLocallyFiniteSet_lieSpan_of_finite
    {L : LieSubalgebra R (End R V)} (hLln : IsLocallyNilpotentSet (L : Set (End R V)))
    (hfg : ∃ Δ : Set (End R V), Δ.Finite ∧ LieSubalgebra.lieSpan R (End R V) Δ = L) :
    IsLocallyFiniteSet (L : Set (End R V)) := by
  obtain ⟨Δ, hΔfin, rfl⟩ := hfg
  exact isLocallyFiniteSet_lieSpan_iff.mpr
    ((hLln.mono LieSubalgebra.subset_lieSpan).isLocallyFiniteSet_of_finite hΔfin)

end LocallyNilpotentLie

/-! ### 2. Multi-operator separation witnesses -/

section Witnesses

private def oddSwap (k : ℕ) : ℕ := if k % 2 = 0 then k + 1 else k - 1

private theorem oddSwap_involutive : Function.Involutive oddSwap := by
  intro k
  dsimp only [oddSwap]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have hmod : (k + 1) % 2 = 1 := by omega
    simp [hk, hmod]
  · have hkpos : 0 < k := by omega
    have hmod : (k - 1) % 2 = 0 := by omega
    simp [hk, hmod]
    omega

private def posSwap (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k % 2 = 1 then k + 1 else k - 1

private theorem posSwap_involutive : Function.Involutive posSwap := by
  intro k
  dsimp only [posSwap]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have hk1 : k - 1 ≠ 0 := by omega
      have hmod : (k - 1) % 2 = 1 := by omega
      simp [hkpos.ne', hk, hk1, hmod]
      omega
    · have hmod : (k + 1) % 2 = 0 := by omega
      simp [hkpos.ne', hk, hmod]

private noncomputable def invOp₁ : End ℚ (ℕ →₀ ℚ) := Finsupp.lmapDomain ℚ ℚ oddSwap

private noncomputable def invOp₂ : End ℚ (ℕ →₀ ℚ) := Finsupp.lmapDomain ℚ ℚ posSwap

private theorem invOp₁_apply_apply (x : ℕ →₀ ℚ) : invOp₁ (invOp₁ x) = x := by
  simp only [invOp₁, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp,
    oddSwap_involutive.comp_self, Finsupp.mapDomain_id]

private theorem invOp₂_apply_apply (x : ℕ →₀ ℚ) : invOp₂ (invOp₂ x) = x := by
  simp only [invOp₂, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp,
    posSwap_involutive.comp_self, Finsupp.mapDomain_id]

private theorem invOp₁_single (k : ℕ) (c : ℚ) :
    invOp₁ (Finsupp.single k c) = Finsupp.single (oddSwap k) c := by
  simp [invOp₁, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private theorem invOp₂_single (k : ℕ) (c : ℚ) :
    invOp₂ (Finsupp.single k c) = Finsupp.single (posSwap k) c := by
  simp [invOp₂, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private theorem invOp_comp_pow_single_zero (n : ℕ) :
    ((invOp₂ * invOp₁) ^ n) (Finsupp.single 0 (1 : ℚ)) = Finsupp.single (2 * n) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp, invOp₁_single, invOp₂_single]
    have h₁ : oddSwap (2 * n) = 2 * n + 1 := by simp [oddSwap]
    have h₂ : posSwap (2 * n + 1) = 2 * (n + 1) := by
      have hmod : (2 * n + 1) % 2 = 1 := by omega
      simp [posSwap, hmod]
      omega
    rw [h₁, h₂]

private theorem finsupp_single_trunc {ι : Type*} (v : ι →₀ ℚ) (s : Finset ι)
    (hs : ∀ k, v k ≠ 0 → k ∈ s) :
    v = ∑ k ∈ s, Finsupp.single k (v k) := by
  ext m
  simp only [sum_apply]
  by_cases hm : m ∈ s
  · rw [Finset.sum_eq_single m (fun k _ hkm ↦ Finsupp.single_eq_of_ne hkm.symm)
      (fun h ↦ (h hm).elim), Finsupp.single_eq_same]
  · have hvm : v m = 0 := by
      by_contra hne
      exact hm (hs m hne)
    rw [hvm, Finset.sum_eq_zero fun k hk ↦ Finsupp.single_eq_of_ne (by rintro rfl; exact hm hk)]

private theorem add_invOp_pow_single_zero (n : ℕ) :
    (((invOp₁ + invOp₂) ^ n) (Finsupp.single 0 (1 : ℚ))) n = 1 ∧
      ∀ m > n, (((invOp₁ + invOp₂) ^ n) (Finsupp.single 0 (1 : ℚ))) m = 0 := by
  induction n with
  | zero =>
    refine ⟨by simp, fun m hm ↦ ?_⟩
    simp [hm.ne']
  | succ n ih =>
    let v := ((invOp₁ + invOp₂) ^ n) (Finsupp.single 0 (1 : ℚ))
    have hpow : ((invOp₁ + invOp₂) ^ (n + 1)) (Finsupp.single 0 (1 : ℚ)) =
        invOp₁ v + invOp₂ v := by
      rw [pow_succ', mul_apply_eq_comp, LinearMap.add_apply]
    have hv_sum : v = ∑ k ∈ Finset.range (n + 1), Finsupp.single k (v k) :=
      finsupp_single_trunc v (Finset.range (n + 1)) fun k hne ↦ by
        refine Finset.mem_range.mpr ?_
        by_contra hge
        exact hne (ih.2 k (by omega))
    have heval : ∀ m ≥ n + 1, (invOp₁ v + invOp₂ v) m =
        if m = n + 1 then v n else 0 := by
      intro m hm
      conv_lhs =>
        rw [hv_sum, map_sum, map_sum, add_apply, sum_apply, sum_apply,
          ← Finset.sum_add_distrib]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (invOp₁ (Finsupp.single k (v k))) m + (invOp₂ (Finsupp.single k (v k))) m =
            if k = n ∧ m = n + 1 then v n else 0 := by
        intro k hk
        have hklt : k < n + 1 := Finset.mem_range.mp hk
        rw [invOp₁_single, invOp₂_single, Finsupp.single_apply, Finsupp.single_apply]
        by_cases hkn : k = n
        · subst hkn
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · have ho : oddSwap 0 = 1 := by simp [oddSwap]
            have hp : posSwap 0 = 0 := by simp [posSwap]
            have hpne : m ≠ 0 := by omega
            rw [ho, hp, ite_eq_right hpne, add_zero]
            by_cases hm1 : m = 1 <;> simp [hm1]
          · rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
            · have hk1 : k % 2 ≠ 1 := by omega
              have ho : oddSwap k = k + 1 := by simp [oddSwap, hmod]
              have hp : posSwap k = k - 1 := by simp [posSwap, hkpos.ne', hk1]
              have hpne : m ≠ k - 1 := by omega
              rw [ho, hp, ite_eq_right hpne, add_zero]
              by_cases hm1 : m = k + 1 <;> simp [hm1]
            · have hk0 : k % 2 ≠ 0 := by omega
              have ho : oddSwap k = k - 1 := by simp [oddSwap, hk0]
              have hp : posSwap k = k + 1 := by simp [posSwap, hkpos.ne', hmod]
              have hone : m ≠ k - 1 := by omega
              rw [ho, hp, ite_eq_right hone, zero_add]
              by_cases hm1 : m = k + 1 <;> simp [hm1]
        · have ho : m ≠ oddSwap k := by
            dsimp only [oddSwap]
            rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod <;> simp [hmod] <;> omega
          have hp : m ≠ posSwap k := by
            dsimp only [posSwap]
            rcases Nat.eq_zero_or_pos k with rfl | hkpos
            · simp; omega
            · rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod <;>
                simp [hkpos.ne', hmod] <;> omega
          simp [ho, hp, hkn]
      rw [Finset.sum_congr rfl hterm]
      split_ifs with hmn
      · subst hmn
        rw [Finset.sum_eq_single n (fun k _ hkn ↦ by simp [hkn])
          (fun hn ↦ by simp at hn)]
        simp
      · exact Finset.sum_eq_zero fun k _ ↦ by simp [hmn]
    rw [hpow]
    refine ⟨?_, fun m hm ↦ ?_⟩
    · rw [heval (n + 1) le_rfl, ite_eq_left rfl, ih.1]
    · rw [heval m (by omega), ite_eq_right hm.ne']

private theorem lie_invOp_pow_single_zero (n : ℕ) :
    ((((invOp₁ * invOp₂ - invOp₂ * invOp₁) : End ℚ (ℕ →₀ ℚ)) ^ n) (Finsupp.single 0 (1 : ℚ)))
      (2 * n) = (-1 : ℚ) ^ n ∧
      ∀ m > 2 * n, ((((invOp₁ * invOp₂ - invOp₂ * invOp₁) : End ℚ (ℕ →₀ ℚ)) ^ n)
        (Finsupp.single 0 (1 : ℚ))) m = 0 := by
  let C : End ℚ (ℕ →₀ ℚ) := invOp₁ * invOp₂ - invOp₂ * invOp₁
  induction n with
  | zero =>
    refine ⟨by simp, fun m hm ↦ ?_⟩
    simp [hm.ne']
  | succ n ih =>
    let v := (C ^ n) (Finsupp.single 0 (1 : ℚ))
    have hpow : (C ^ (n + 1)) (Finsupp.single 0 (1 : ℚ)) = C v := by
      rw [pow_succ', mul_apply_eq_comp]
    have hv_sum : v = ∑ k ∈ Finset.range (2 * n + 1), Finsupp.single k (v k) :=
      finsupp_single_trunc v (Finset.range (2 * n + 1)) fun k hne ↦ by
        refine Finset.mem_range.mpr ?_
        by_contra hge
        exact hne (ih.2 k (by omega))
    have hC_single : ∀ k : ℕ, C (Finsupp.single k (v k)) =
        Finsupp.single (oddSwap (posSwap k)) (v k) -
          Finsupp.single (posSwap (oddSwap k)) (v k) := fun k ↦ by
      simp [C, mul_apply_eq_comp, invOp₁_single, invOp₂_single]
    have h_bound₂ : ∀ k, posSwap (oddSwap k) ≤ k + 2 := fun k ↦ by
      dsimp only [oddSwap, posSwap]
      rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
      · have hmod1 : (k + 1) % 2 = 1 := by omega
        simp [hmod, hmod1]
      · split_ifs <;> omega
    have h_odd₁ : ∀ k < 2 * n + 1, oddSwap (posSwap k) < 2 * n + 2 := fun k hk ↦ by
      dsimp only [oddSwap, posSwap]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
        · have hk1 : k % 2 ≠ 1 := by omega
          have hmod1 : (k - 1) % 2 = 1 := by omega
          simp [hkpos.ne', hk1, hmod1]
          omega
        · have hmod1 : (k + 1) % 2 = 0 := by omega
          simp [hkpos.ne', hmod, hmod1]
          omega
    have h_two_n : posSwap (oddSwap (2 * n)) = 2 * n + 2 := by
      dsimp only [oddSwap, posSwap]
      have h0 : (2 * n) % 2 = 0 := by omega
      have hmod1 : (2 * n + 1) % 2 = 1 := by omega
      simp [h0, hmod1]
    have heval : ∀ m ≥ 2 * (n + 1), (C v) m = if m = 2 * (n + 1) then -(v (2 * n)) else 0 := by
      intro m hm
      conv_lhs => rw [hv_sum, map_sum, sum_apply]
      have hterm : ∀ k ∈ Finset.range (2 * n + 1),
          (C (Finsupp.single k (v k))) m =
            if k = 2 * n ∧ m = 2 * (n + 1) then -(v (2 * n)) else 0 := by
        intro k hk
        have hklt : k < 2 * n + 1 := Finset.mem_range.mp hk
        rw [hC_single k, sub_apply, Finsupp.single_apply, Finsupp.single_apply]
        have h1 : m ≠ oddSwap (posSwap k) := by have := h_odd₁ k hklt; omega
        rw [ite_eq_right h1, zero_sub]
        by_cases hk2 : k = 2 * n
        · subst hk2
          rw [h_two_n]
          by_cases hmeq : m = 2 * (n + 1)
          · subst hmeq
            have h22 : 2 * (n + 1) = 2 * n + 2 := by omega
            simp [h22]
          · have h22 : m ≠ 2 * n + 2 := by omega
            simp [h22, hmeq]
        · have h2 : m ≠ posSwap (oddSwap k) := by have := h_bound₂ k; omega
          rw [ite_eq_right h2, neg_zero, ite_eq_right fun h ↦ hk2 h.1]
      rw [Finset.sum_congr rfl hterm]
      split_ifs with hmeq
      · subst hmeq
        rw [Finset.sum_eq_single (2 * n) (fun k _ hk2 ↦ by simp [hk2]) (fun h ↦ by simp at h)]
        simp
      · exact Finset.sum_eq_zero fun k _ ↦ by simp [hmeq]
    rw [hpow]
    refine ⟨?_, fun m hm ↦ ?_⟩
    · rw [heval (2 * (n + 1)) le_rfl, ite_eq_left rfl, ih.1, pow_succ', neg_mul, one_mul]
    · rw [heval m (by omega), ite_eq_right hm.ne']

/-- Separation witness: two locally finite involutions `T₁, T₂` on `ℕ →₀ ℚ` whose pair, sum, and
commutator fail to be locally finite. -/
theorem not_isLocallyFiniteSet_involutionsPair :
    ∃ T₁ T₂ : End ℚ (ℕ →₀ ℚ),
      IsLocallyFinite T₁ ∧ IsLocallyFinite T₂ ∧
      ¬ IsLocallyFiniteSet ({T₁, T₂} : Set (End ℚ (ℕ →₀ ℚ))) ∧
      ¬ IsLocallyFinite (T₁ + T₂) ∧
      ¬ IsLocallyFinite (T₁ * T₂ - T₂ * T₁) := by
  refine ⟨invOp₁, invOp₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isLocallyFinite_iff_forall_isEndoFinite]
    exact fun v ↦ PaperLib.LinearMap.isEndoFinite_of_apply_apply_eq (invOp₁_apply_apply v)
  · rw [isLocallyFinite_iff_forall_isEndoFinite]
    exact fun v ↦ PaperLib.LinearMap.isEndoFinite_of_apply_apply_eq (invOp₂_apply_apply v)
  · intro hnot
    obtain ⟨U, hUFG, he₀, hUinv⟩ := isLocallyFiniteSet_iff.mp hnot (Finsupp.single 0 (1 : ℚ))
    obtain ⟨s, hs⟩ := hUFG
    let N : ℕ := s.sup (fun f ↦ f.support.sup id) + 1
    have hpowU : ∀ n : ℕ, ((invOp₂ * invOp₁) ^ n) (Finsupp.single 0 (1 : ℚ)) ∈ U := by
      intro n
      induction n with
      | zero => simpa using he₀
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        exact hUinv invOp₂ (by simp) _ (hUinv invOp₁ (by simp) _ ih)
    have hle : U ≤ LinearMap.ker (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) (2 * N)) := by
      rw [← hs, Submodule.span_le]
      intro f hf
      rw [SetLike.mem_coe, LinearMap.mem_ker, FunLike.evalLinearMap_apply]
      by_contra hne
      have hsup : 2 * N ≤ f.support.sup id :=
        Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
      have hfs : f.support.sup id ≤ s.sup (fun g ↦ g.support.sup id) :=
        Finset.le_sup (f := fun g : ℕ →₀ ℚ ↦ g.support.sup id) hf
      omega
    have hzero : FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) (2 * N)
        (((invOp₂ * invOp₁) ^ N) (Finsupp.single 0 (1 : ℚ))) = 0 := hle (hpowU N)
    rw [invOp_comp_pow_single_zero, FunLike.evalLinearMap_apply, Finsupp.single_eq_same] at hzero
    exact one_ne_zero hzero
  · rw [isLocallyFinite_iff_forall_isEndoFinite]
    intro hfin
    obtain ⟨s, hs⟩ := hfin (Finsupp.single 0 (1 : ℚ))
    let N : ℕ := s.sup (fun f ↦ f.support.sup id) + 1
    have hle : Submodule.span ℚ (s : Set (ℕ →₀ ℚ)) ≤
        LinearMap.ker (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) N) := by
      rw [Submodule.span_le]
      intro f hf
      rw [SetLike.mem_coe, LinearMap.mem_ker, FunLike.evalLinearMap_apply]
      by_contra hne
      have hsup : N ≤ f.support.sup id :=
        Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
      have hfs : f.support.sup id ≤ s.sup (fun g ↦ g.support.sup id) :=
        Finset.le_sup (f := fun g : ℕ →₀ ℚ ↦ g.support.sup id) hf
      omega
    have hmem : ((invOp₁ + invOp₂) ^ N) (Finsupp.single 0 (1 : ℚ)) ∈
        Submodule.span ℚ (s : Set (ℕ →₀ ℚ)) := by
      rw [hs]
      exact Submodule.subset_span ⟨N, rfl⟩
    have hzero : FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) N
        (((invOp₁ + invOp₂) ^ N) (Finsupp.single 0 (1 : ℚ))) = 0 := hle hmem
    rw [FunLike.evalLinearMap_apply, (add_invOp_pow_single_zero N).1] at hzero
    exact one_ne_zero hzero
  · rw [isLocallyFinite_iff_forall_isEndoFinite]
    intro hfin
    obtain ⟨s, hs⟩ := hfin (Finsupp.single 0 (1 : ℚ))
    let N : ℕ := s.sup (fun f ↦ f.support.sup id) + 1
    have hle : Submodule.span ℚ (s : Set (ℕ →₀ ℚ)) ≤
        LinearMap.ker (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) (2 * N)) := by
      rw [Submodule.span_le]
      intro f hf
      rw [SetLike.mem_coe, LinearMap.mem_ker, FunLike.evalLinearMap_apply]
      by_contra hne
      have hsup : 2 * N ≤ f.support.sup id :=
        Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
      have hfs : f.support.sup id ≤ s.sup (fun g ↦ g.support.sup id) :=
        Finset.le_sup (f := fun g : ℕ →₀ ℚ ↦ g.support.sup id) hf
      omega
    have hmem : (((invOp₁ * invOp₂ - invOp₂ * invOp₁) : End ℚ (ℕ →₀ ℚ)) ^ N)
        (Finsupp.single 0 (1 : ℚ)) ∈ Submodule.span ℚ (s : Set (ℕ →₀ ℚ)) := by
      rw [hs]
      exact Submodule.subset_span ⟨N, rfl⟩
    have hzero : FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) (2 * N)
        ((((invOp₁ * invOp₂ - invOp₂ * invOp₁) : End ℚ (ℕ →₀ ℚ)) ^ N)
          (Finsupp.single 0 (1 : ℚ))) = 0 := hle hmem
    rw [FunLike.evalLinearMap_apply, (lie_invOp_pow_single_zero N).1] at hzero
    exact pow_ne_zero N (neg_ne_zero.mpr one_ne_zero) hzero

/-- Nilpotent block operator `F_n` on `(ℕ × ℕ) →₀ ℚ` sending `(0, 0) ↦ (n + 1, 1)` and
`(n + 1, j) ↦ (n + 1, j + 1)` for `1 ≤ j ≤ n` and annihilating all other basis vectors. -/
@[expose] noncomputable def nilBlockOp (n : ℕ) : End ℚ ((ℕ × ℕ) →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun p : ℕ × ℕ ↦
    if p = (0, 0) then Finsupp.single (n + 1, 1) 1
    else if p.1 = n + 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ n then Finsupp.single (n + 1, p.2 + 1) 1
    else 0

/-- Explicit definitional unfolding of `Module.End.nilBlockOp`. -/
theorem nilBlockOp_def (n : ℕ) :
    nilBlockOp n = Finsupp.linearCombination ℚ fun p : ℕ × ℕ ↦
      if p = (0, 0) then Finsupp.single (n + 1, 1) 1
      else if p.1 = n + 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ n then Finsupp.single (n + 1, p.2 + 1) 1
      else 0 :=
  rfl

private theorem prefixWord_prod_succ_apply {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (D : ℕ → End R V) (k : ℕ) (x : V) :
    (prefixWord D (k + 1)).prod x =
      (prefixWord (fun i ↦ D (i + 1)) k).prod (D 0 x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prefixWord_succ, List.prod_cons, mul_apply_eq_comp, ih, prefixWord_succ, List.prod_cons,
      mul_apply_eq_comp]

private theorem prefixWord_prod_eq_zero_of_le {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (D : ℕ → End R V) {m n : ℕ} (hmn : m ≤ n) {x : V}
    (hm : (prefixWord D m).prod x = 0) : (prefixWord D n).prod x = 0 := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn
    exact hm
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact hm
    · rw [prefixWord_succ, List.prod_cons, mul_apply_eq_comp, ih (Nat.lt_succ_iff.mp hlt),
        map_zero]

@[simp]
private theorem nilBlockOp_single_zero (n : ℕ) (c : ℚ) :
    nilBlockOp n (Finsupp.single (0, 0) c) = Finsupp.single (n + 1, 1) c := by
  simp [nilBlockOp, Finsupp.linearCombination_single, Finsupp.smul_single]

private theorem nilBlockOp_single_block (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) (c : ℚ) :
    nilBlockOp n (Finsupp.single (n + 1, j) c) = Finsupp.single (n + 1, j + 1) c := by
  have hne : (n + 1, j) ≠ (0, 0) := by simp
  simp [nilBlockOp, Finsupp.linearCombination_single, hne, hj1, hjn, Finsupp.smul_single]

private theorem nilBlockOp_single_other (n : ℕ) {p : ℕ × ℕ} (hp0 : p ≠ (0, 0))
    (hp1 : ¬ (p.1 = n + 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ n)) (c : ℚ) :
    nilBlockOp n (Finsupp.single p c) = 0 := by
  simp [nilBlockOp, Finsupp.linearCombination_single, hp0, hp1]

private theorem nilBlockOp_word_block (n : ℕ) (D : ℕ → End ℚ ((ℕ × ℕ) →₀ ℚ))
    (hD : ∀ i, D i ∈ Set.range nilBlockOp) :
    ∀ (m j : ℕ), 1 ≤ j → n + 1 - j ≤ m →
      ∀ (k : ℕ), 1 ≤ k → n + 2 - j ≤ k → ∀ c : ℚ,
        (prefixWord D k).prod (Finsupp.single (n + 1, j) c) = 0 := by
  intro m
  induction m generalizing D with
  | zero =>
    intro j hj1 hmj k hk1 hk c
    have hjn : ¬ j ≤ n := by omega
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · omega
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      rw [prefixWord_prod_succ_apply]
      obtain ⟨r, hr⟩ := hD 0
      have hr_other : ¬ ((n + 1, j).1 = r + 1 ∧ 1 ≤ (n + 1, j).2 ∧ (n + 1, j).2 ≤ r) := by
        intro ⟨h1, _, h3⟩
        have : n = r := by omega
        subst this
        exact hjn h3
      rw [← hr, nilBlockOp_single_other r (by simp) hr_other, map_zero]
  | succ m ih =>
    intro j hj1 hmj k hk1 hk c
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · omega
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      rw [prefixWord_prod_succ_apply]
      obtain ⟨r, hr⟩ := hD 0
      rw [← hr]
      by_cases hcond : r = n ∧ j ≤ n
      · rcases hcond with ⟨rfl, hjn⟩
        rw [nilBlockOp_single_block r j hj1 hjn]
        exact ih (fun i ↦ D (i + 1)) (fun i ↦ hD (i + 1)) (j + 1) (by omega) (by omega) k'
          (by omega) (by omega) c
      · have hnot : ¬ ((n + 1, j).1 = r + 1 ∧ 1 ≤ (n + 1, j).2 ∧ (n + 1, j).2 ≤ r) := by
          intro ⟨h1, _, h3⟩
          exact hcond ⟨by omega, by omega⟩
        rw [nilBlockOp_single_other r (by simp) hnot, map_zero]

private theorem nilBlockOp_word_single (p : ℕ × ℕ) (D : ℕ → End ℚ ((ℕ × ℕ) →₀ ℚ))
    (hD : ∀ i, D i ∈ Set.range nilBlockOp) (c : ℚ) :
    ∃ k > 0, (prefixWord D k).prod (Finsupp.single p c) = 0 := by
  rcases eq_or_ne p (0, 0) with rfl | hp0
  · obtain ⟨n, hn⟩ := hD 0
    refine ⟨n + 2, by omega, ?_⟩
    rw [show n + 2 = (n + 1) + 1 by rfl, prefixWord_prod_succ_apply, ← hn, nilBlockOp_single_zero]
    exact nilBlockOp_word_block n (fun i ↦ D (i + 1)) (fun i ↦ hD (i + 1)) n 1 le_rfl (by omega)
      (n + 1) (by omega) (by omega) c
  · rcases p with ⟨a, b⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · refine ⟨1, Nat.one_pos, ?_⟩
      rw [prefixWord_prod_succ_apply]
      obtain ⟨r, hr⟩ := hD 0
      rw [← hr, nilBlockOp_single_other r hp0 (by simp), prefixWord_zero, List.prod_nil,
        one_apply_eq_self]
    · by_cases hb : 1 ≤ b ∧ b ≤ a
      · refine ⟨a + 1 - b, by omega, ?_⟩
        obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
        simpa [Nat.succ_sub hb.2] using nilBlockOp_word_block a' D hD (a' + 1 - b) b hb.1 (by omega)
          (a' + 2 - b) (by omega) (by omega) c
      · refine ⟨1, Nat.one_pos, ?_⟩
        rw [prefixWord_prod_succ_apply]
        obtain ⟨r, hr⟩ := hD 0
        have hnot : ¬ ((a, b).1 = r + 1 ∧ 1 ≤ (a, b).2 ∧ (a, b).2 ≤ r) := by
          intro ⟨h1, h2, h3⟩
          exact hb ⟨h2, by omega⟩
        rw [← hr, nilBlockOp_single_other r hp0 hnot, prefixWord_zero, List.prod_nil,
          one_apply_eq_self]

private theorem nilBlockOp_pow_single_zero (n : ℕ) (j : ℕ) (hj : j ≤ n + 1) :
    ((nilBlockOp n) ^ j) (Finsupp.single (0, 0) (1 : ℚ)) =
      if j = 0 then Finsupp.single (0, 0) 1 else Finsupp.single (n + 1, j) 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih (by omega)]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp
    · rw [ite_eq_right hjpos.ne', nilBlockOp_single_block n j hjpos (by omega),
        ite_eq_right (by omega)]

/-- The family `{nilBlockOp n | n ∈ ℕ}` on `(ℕ × ℕ) →₀ ℚ` is locally nilpotent. -/
theorem isLocallyNilpotentSet_nilBlockOp :
    IsLocallyNilpotentSet (Set.range nilBlockOp) := by
  classical
  intro x D hD
  choose k hk_pos hk_zero using fun p : ℕ × ℕ ↦ nilBlockOp_word_single p D hD (x p)
  let N : ℕ := max 1 (x.support.sup k)
  refine ⟨N, by positivity, ?_⟩
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hle : k p ≤ N := le_trans (Finset.le_sup hp) (le_max_right _ _)
  exact prefixWord_prod_eq_zero_of_le D hle (hk_zero p)

/-- The family `{nilBlockOp n | n ∈ ℕ}` on `(ℕ × ℕ) →₀ ℚ` is weakly locally finite. -/
theorem isWeaklyLocallyFiniteSet_nilBlockOp :
    IsWeaklyLocallyFiniteSet (Set.range nilBlockOp) :=
  isLocallyNilpotentSet_nilBlockOp.isWeaklyLocallyFiniteSet

/-- The family `{nilBlockOp n | n ∈ ℕ}` on `(ℕ × ℕ) →₀ ℚ` is not uniformly locally nilpotent. -/
theorem not_isUniformlyLocallyNilpotentSet_nilBlockOp :
    ¬ IsUniformlyLocallyNilpotentSet (Set.range nilBlockOp) := by
  rw [isUniformlyLocallyNilpotentSet_iff]
  push Not
  refine ⟨Finsupp.single (0, 0) 1, fun n hn ↦ ?_⟩
  refine ⟨List.replicate n (nilBlockOp n), fun F hF ↦ ?_, by simp, ?_⟩
  · obtain rfl := List.eq_of_mem_replicate hF
    exact ⟨n, rfl⟩
  · rw [List.prod_replicate, nilBlockOp_pow_single_zero n n (Nat.le_succ n), ite_eq_right hn.ne']
    exact Finsupp.single_ne_zero.mpr one_ne_zero

/-- The family `{nilBlockOp n | n ∈ ℕ}` on `(ℕ × ℕ) →₀ ℚ` is not locally finite. -/
theorem not_isLocallyFiniteSet_nilBlockOp :
    ¬ IsLocallyFiniteSet (Set.range nilBlockOp) := by
  intro hnot
  obtain ⟨U, hUFG, h0U, hUinv⟩ := isLocallyFiniteSet_iff.mp hnot (Finsupp.single (0, 0) (1 : ℚ))
  obtain ⟨s, hs⟩ := hUFG
  let N : ℕ := s.sup (fun f ↦ f.support.sup Prod.fst) + 1
  have hle : U ≤ LinearMap.ker (FunLike.evalLinearMap ℚ ((ℕ × ℕ) →₀ ℚ) (N, 1)) := by
    rw [← hs, Submodule.span_le]
    intro f hf
    rw [SetLike.mem_coe, LinearMap.mem_ker, FunLike.evalLinearMap_apply]
    by_contra hne
    have hsup : N ≤ f.support.sup Prod.fst :=
      Finset.le_sup (f := Prod.fst) (Finsupp.mem_support_iff.mpr hne)
    have hfs : f.support.sup Prod.fst ≤ s.sup (fun g ↦ g.support.sup Prod.fst) :=
      Finset.le_sup (f := fun g : (ℕ × ℕ) →₀ ℚ ↦ g.support.sup Prod.fst) hf
    omega
  have hmem : Finsupp.single (N, 1) (1 : ℚ) ∈ U := by
    have hN : N = (N - 1) + 1 := by omega
    rw [hN, ← nilBlockOp_single_zero (N - 1) 1]
    exact hUinv (nilBlockOp (N - 1)) ⟨N - 1, rfl⟩ _ h0U
  have hzero : FunLike.evalLinearMap ℚ ((ℕ × ℕ) →₀ ℚ) (N, 1)
      (Finsupp.single (N, 1) 1) = 0 := hle hmem
  simp at hzero

end Witnesses

end Module.End

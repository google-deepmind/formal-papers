module

public import PaperLib.AlgebraicGeometry.FlagVarieties.CompleteFlag
public import PaperLib.GroupTheory.Coxeter.TitsSystem.Chamber
public import TauCeti.GroupTheory.TitsSystem.Parabolic.DoubleCoset
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell

/-!
# Parabolic Bruhat Cells and Bott--Samelson Subword Unions

This module establishes the parabolic Bruhat cellular decomposition and Bott--Samelson subword cell
union on $G / P_J$ for arbitrary Tits systems, together with explicit inversion-coordinate Bruhat
cells on the complete flag set $\mathrm{Fl}_n(K^n)$.

## Main declarations

- `TauCeti.TitsSystem.parabolicSchubertCell`, `TauCeti.TitsSystem.parabolicSchubertCell_tfae`,
  `TauCeti.TitsSystem.pairwise_disjoint_parabolicSchubertCell`,
  `TauCeti.TitsSystem.iUnion_parabolicSchubertCell_eq_univ`
- `TauCeti.TitsSystem.rankOneParabolicProd`,
  `TauCeti.TitsSystem.standardParabolic_singleton_mul_bruhatCell`,
  `TauCeti.TitsSystem.rankOneParabolicProd_mul_subgroupB`,
  `TauCeti.TitsSystem.image_mk_rankOneParabolicProd_mul_standardParabolic`
- `Module.CompleteFlag.bruhatCell`, `Module.CompleteFlag.bruhatCellEquivFun`,
  `Module.CompleteFlag.pairwise_disjoint_bruhatCell`,
  `Module.CompleteFlag.iUnion_bruhatCell_eq_univ`

## References

* Mark Colarusso, Sam Evens, *Orbits on a product of two flags and a line and the Bruhat Order,
  I*, arXiv:2502.10912 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

/-! ### Parabolic Bruhat cell paving and Bott--Samelson subword unions for Tits systems -/

namespace TauCeti.TitsSystem

universe u

variable {G : Type u} [Group G] (T : TitsSystem G)

/-- Every left coset $w W_J$ in the Weyl group of a Tits system contains a unique minimal coset
representative $w_0 \in W^J$. -/
theorem existsUnique_isMinimalCosetRep_coset (J : Set T.simple) (w : T.WeylGroup) :
    ∃! w₀ : T.WeylGroup,
      w⁻¹ * w₀ ∈ T.coxeterSystem.parabolic J ∧ T.coxeterSystem.IsMinimalCosetRep J w₀ := by
  refine ⟨T.coxeterSystem.minimalCosetRep J w,
    ⟨T.coxeterSystem.inv_mul_minimalCosetRep_mem J w,
      T.coxeterSystem.isMinimalCosetRep_minimalCosetRep J w⟩, ?_⟩
  rintro w₀ ⟨hcoset, hmin⟩
  exact T.coxeterSystem.eq_minimalCosetRep_iff.mpr ⟨hmin, hcoset⟩

/-- An element $w_0 \in W$ is a minimal coset representative in $W^J$ if and only if
$\ell(w_0) < \ell(w_0 s)$ for every $s \in J$. -/
theorem isMinimalCosetRep_iff_length_lt (J : Set T.simple) (w₀ : T.WeylGroup) :
    T.coxeterSystem.IsMinimalCosetRep J w₀ ↔
      ∀ s ∈ J, T.coxeterSystem.length w₀ < T.coxeterSystem.length (w₀ * (s : T.WeylGroup)) := by
  rw [T.coxeterSystem.isMinimalCosetRep_iff]
  refine forall₂_congr fun s _ ↦ ⟨fun hnot ↦ ?_, fun hlt hdesc ↦ ?_⟩
  · have heq := T.coxeterSystem.not_isRightDescent_iff.mp hnot
    rw [T.coxeterSystem_simple] at heq; omega
  · have heq := T.coxeterSystem.isRightDescent_iff.mp hdesc
    rw [T.coxeterSystem_simple] at heq; omega

/-- The **parabolic Schubert cell** $C_w^{P_J} \coloneqq \pi_J(B w B) \subseteq G / P_J$ under the
quotient projection $\pi_J : G \to G / P_J$. -/
noncomputable def parabolicSchubertCell (J : Set T.simple) (w : T.WeylGroup) :
    Set (G ⧸ T.standardParabolic J) :=
  QuotientGroup.mk '' T.bruhatCell w

/-- Definitional unfolding of `TauCeti.TitsSystem.parabolicSchubertCell` as the image of
`T.bruhatCell w` under `QuotientGroup.mk`. -/
theorem parabolicSchubertCell_def (J : Set T.simple) (w : T.WeylGroup) :
    T.parabolicSchubertCell J w = QuotientGroup.mk '' T.bruhatCell w := rfl

/-- Membership characterization for `TauCeti.TitsSystem.parabolicSchubertCell`. -/
@[simp, grind =]
theorem mem_parabolicSchubertCell_iff {J : Set T.simple} {w : T.WeylGroup}
    {x : G ⧸ T.standardParabolic J} :
    x ∈ T.parabolicSchubertCell J w ↔ ∃ g ∈ T.bruhatCell w, QuotientGroup.mk g = x := Iff.rfl

/-- The preimage $\pi_J^{-1}(C_w^{P_J})$ in $G$ equals $B w B \cdot P_J$. -/
theorem preimage_mk_parabolicSchubertCell (J : Set T.simple) (w : T.WeylGroup) :
    (QuotientGroup.mk : G → G ⧸ T.standardParabolic J) ⁻¹' T.parabolicSchubertCell J w =
      T.bruhatCell w * (T.standardParabolic J : Set G) := by
  ext g
  simp only [Set.mem_preimage, mem_parabolicSchubertCell_iff, QuotientGroup.eq]
  constructor
  · rintro ⟨h, hh, hmem⟩; exact ⟨h, hh, h⁻¹ * g, hmem, mul_inv_cancel_left h g⟩
  · rintro ⟨h, hh, _, hp, rfl⟩; exact ⟨h, hh, by rwa [inv_mul_cancel_left]⟩

/-- A coset $g P_J \in G / P_J$ belongs to $C_w^{P_J}$ if and only if $g \in B (w v) B$ for some
$v \in W_J$. -/
theorem mk_mem_parabolicSchubertCell_iff {J : Set T.simple} {w : T.WeylGroup} {g : G} :
    (QuotientGroup.mk g : G ⧸ T.standardParabolic J) ∈ T.parabolicSchubertCell J w ↔
      ∃ v ∈ T.coxeterSystem.parabolic J, g ∈ T.bruhatCell (w * v) := by
  rw [← Set.mem_preimage, T.preimage_mk_parabolicSchubertCell,
    T.mem_bruhatCell_mul_standardParabolic_iff, ← PaperLib.TitsSystem.coxeterSystem_parabolic T]

/-- Every parabolic Schubert cell $C_w^{P_J} \subseteq G / P_J$ is nonempty. -/
theorem parabolicSchubertCell_nonempty (J : Set T.simple) (w : T.WeylGroup) :
    (T.parabolicSchubertCell J w).Nonempty := by
  obtain ⟨n, -, hn⟩ := T.exists_mem_bruhatCell w
  exact ⟨QuotientGroup.mk (n : G), n, hn, rfl⟩

private theorem inv_mul_mem_parabolic_of_mem_inter {J : Set T.simple} {w₁ w₂ : T.WeylGroup}
    {x : G ⧸ T.standardParabolic J}
    (hx : x ∈ T.parabolicSchubertCell J w₁ ∩ T.parabolicSchubertCell J w₂) :
    w₁⁻¹ * w₂ ∈ T.coxeterSystem.parabolic J := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨v₁, hv₁, hg₁⟩ := T.mk_mem_parabolicSchubertCell_iff.mp hx.1
  obtain ⟨v₂, hv₂, hg₂⟩ := T.mk_mem_parabolicSchubertCell_iff.mp hx.2
  have hw : w₁ * v₁ = w₂ * v₂ := T.eq_of_mem_bruhatCell_of_mem hg₁ hg₂
  have hmul : w₁⁻¹ * w₂ = v₁ * v₂⁻¹ := by
    calc
      w₁⁻¹ * w₂ = w₁⁻¹ * (w₂ * v₂) * v₂⁻¹ := by group
      _ = w₁⁻¹ * (w₁ * v₁) * v₂⁻¹ := by rw [hw]
      _ = v₁ * v₂⁻¹ := by group
  exact hmul ▸ mul_mem hv₁ (inv_mem hv₂)

/-- Two Weyl elements $w_1, w_2 \in W$ define the same parabolic Schubert cell in $G / P_J$ if and
only if $w_1^{-1} w_2 \in W_J$. -/
theorem parabolicSchubertCell_eq_iff (J : Set T.simple) (w₁ w₂ : T.WeylGroup) :
    T.parabolicSchubertCell J w₁ = T.parabolicSchubertCell J w₂ ↔
      w₁⁻¹ * w₂ ∈ T.coxeterSystem.parabolic J := by
  constructor
  · intro heq
    obtain ⟨x, hx₁⟩ := T.parabolicSchubertCell_nonempty J w₁
    exact T.inv_mul_mem_parabolic_of_mem_inter ⟨hx₁, heq ▸ hx₁⟩
  · intro hcoset
    ext x; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [T.mk_mem_parabolicSchubertCell_iff, T.mk_mem_parabolicSchubertCell_iff]
    refine ⟨fun ⟨v₁, hv₁, hg⟩ ↦ ⟨(w₁⁻¹ * w₂)⁻¹ * v₁, mul_mem (inv_mem hcoset) hv₁, ?_⟩,
      fun ⟨v₂, hv₂, hg⟩ ↦ ⟨(w₁⁻¹ * w₂) * v₂, mul_mem hcoset hv₂, ?_⟩⟩
    · have heq : w₂ * ((w₁⁻¹ * w₂)⁻¹ * v₁) = w₁ * v₁ := by group
      rwa [heq]
    · have heq : w₁ * (w₁⁻¹ * w₂ * v₂) = w₂ * v₂ := by group
      rwa [heq]

/-- Two parabolic Schubert cells $C_{w_1}^{P_J}$ and $C_{w_2}^{P_J}$ meet if and only if
$w_1^{-1} w_2 \in W_J$. -/
theorem parabolicSchubertCell_inter_nonempty_iff (J : Set T.simple) (w₁ w₂ : T.WeylGroup) :
    (T.parabolicSchubertCell J w₁ ∩ T.parabolicSchubertCell J w₂).Nonempty ↔
      w₁⁻¹ * w₂ ∈ T.coxeterSystem.parabolic J := by
  refine ⟨fun ⟨_, hx⟩ ↦ T.inv_mul_mem_parabolic_of_mem_inter hx, fun hcoset ↦ ?_⟩
  rw [(T.parabolicSchubertCell_eq_iff J w₁ w₂).mpr hcoset, Set.inter_self]
  exact T.parabolicSchubertCell_nonempty J w₂

/-- For all $w_1, w_2 \in W$, the following are equivalent:
(a) $C_{w_1}^{P_J} = C_{w_2}^{P_J}$; (b) $C_{w_1}^{P_J} \cap C_{w_2}^{P_J} \ne \emptyset$; and
(c) $w_1^{-1} w_2 \in W_J$. -/
theorem parabolicSchubertCell_tfae (J : Set T.simple) (w₁ w₂ : T.WeylGroup) :
    List.TFAE [
      T.parabolicSchubertCell J w₁ = T.parabolicSchubertCell J w₂,
      (T.parabolicSchubertCell J w₁ ∩ T.parabolicSchubertCell J w₂).Nonempty,
      w₁⁻¹ * w₂ ∈ T.coxeterSystem.parabolic J] := by
  tfae_have 1 ↔ 3 := T.parabolicSchubertCell_eq_iff J w₁ w₂
  tfae_have 2 ↔ 3 := T.parabolicSchubertCell_inter_nonempty_iff J w₁ w₂
  tfae_finish

/-- Replacing $w \in W$ by its minimal left $W_J$-coset representative leaves the parabolic
Schubert cell $C_w^{P_J}$ unchanged. -/
@[simp]
theorem parabolicSchubertCell_minimalCosetRep (J : Set T.simple) (w : T.WeylGroup) :
    T.parabolicSchubertCell J (T.coxeterSystem.minimalCosetRep J w) =
      T.parabolicSchubertCell J w := by
  rw [T.parabolicSchubertCell_eq_iff]
  simpa using inv_mem (T.coxeterSystem.inv_mul_minimalCosetRep_mem J w)

/-- The assignment $w \mapsto C_w^{P_J}$ is injective on the set $W^J$ of minimal coset
representatives. -/
theorem parabolicSchubertCell_injective_on_minimalCosetRep (J : Set T.simple) :
    Function.Injective (fun w : {w : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J w} ↦
      T.parabolicSchubertCell J w.val) := by
  intro w₁ w₂ h
  exact Subtype.ext (w₁.property.eq_of_inv_mul_mem T.coxeterSystem w₂.property
    ((T.parabolicSchubertCell_eq_iff J w₁.val w₂.val).mp h))

/-- The parabolic Schubert cells $\{C_w^{P_J}\}_{w \in W^J}$ indexed by minimal coset
representatives are pairwise disjoint. -/
theorem pairwise_disjoint_parabolicSchubertCell (J : Set T.simple) :
    Pairwise (Function.onFun Disjoint
      (fun w : {w : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J w} ↦
        T.parabolicSchubertCell J w.val)) := by
  intro w₁ w₂ hne
  rw [Function.onFun, Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
  intro x hx
  exact hne (Subtype.ext (w₁.property.eq_of_inv_mul_mem T.coxeterSystem w₂.property
    (T.inv_mul_mem_parabolic_of_mem_inter hx)))

/-- Parabolic Bruhat decomposition $G / P_J = \bigsqcup_{w \in W^J} C_w^{P_J}$: the parabolic
Schubert cells indexed by minimal coset representatives cover $G / P_J$. -/
theorem iUnion_parabolicSchubertCell_eq_univ (J : Set T.simple) :
    (⋃ w : {w : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J w},
      T.parabolicSchubertCell J w.val) = Set.univ := by
  refine Set.eq_univ_of_forall fun q ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨x, hx, -⟩ := T.existsUnique_mem_bruhatCell g
  refine Set.mem_iUnion.mpr ⟨⟨T.coxeterSystem.minimalCosetRep J x,
    T.coxeterSystem.isMinimalCosetRep_minimalCosetRep J x⟩, ?_⟩
  rw [T.parabolicSchubertCell_minimalCosetRep]
  exact ⟨g, hx, rfl⟩

/-! ### Iterated rank-one parabolic multiplication and Bott--Samelson subword unions -/

/-- Iterated product $P_{\{s_1\}} P_{\{s_2\}} \cdots P_{\{s_m\}} \subseteq G$ of rank-one standard
parabolic subgroups along a word $\omega = (s_1, \dots, s_m)$ of simple reflections. -/
noncomputable def rankOneParabolicProd (T : TitsSystem G) : List T.simple → Set G
  | [] => 1
  | s :: ω => (T.standardParabolic {s} : Set G) * T.rankOneParabolicProd ω

/-- On the empty word, `TauCeti.TitsSystem.rankOneParabolicProd` equals `(1 : Set G)`. -/
@[simp, grind =]
theorem rankOneParabolicProd_nil : T.rankOneParabolicProd [] = (1 : Set G) := rfl

/-- Recursive step of `TauCeti.TitsSystem.rankOneParabolicProd` on a nonempty word `s :: ω`. -/
@[simp, grind =]
theorem rankOneParabolicProd_cons (s : T.simple) (ω : List T.simple) :
    T.rankOneParabolicProd (s :: ω) =
      (T.standardParabolic {s} : Set G) * T.rankOneParabolicProd ω := rfl

/-- At a single letter $s$, `TauCeti.TitsSystem.rankOneParabolicProd` is $P_{\{s\}}$. -/
theorem rankOneParabolicProd_singleton (s : T.simple) :
    T.rankOneParabolicProd [s] = (T.standardParabolic {s} : Set G) := by simp

/-- Multiplicativity of `TauCeti.TitsSystem.rankOneParabolicProd` under word concatenation. -/
theorem rankOneParabolicProd_append (ω₁ ω₂ : List T.simple) :
    T.rankOneParabolicProd (ω₁ ++ ω₂) =
      T.rankOneParabolicProd ω₁ * T.rankOneParabolicProd ω₂ := by
  induction ω₁ with
  | nil => simp
  | cons s ω₁ ih =>
    rw [List.cons_append, rankOneParabolicProd_cons, ih, rankOneParabolicProd_cons, mul_assoc]

/-- A rank-one standard parabolic subgroup decomposes as $P_{\{s\}} = B \cup B s B$. -/
theorem coe_standardParabolic_singleton (s : T.simple) :
    (T.standardParabolic {s} : Set G) =
      (T.subgroupB : Set G) ∪ T.bruhatCell (s : T.WeylGroup) := by
  ext g
  simp only [SetLike.mem_coe, T.mem_standardParabolic_iff,
    ← PaperLib.TitsSystem.coxeterSystem_parabolic T,
    PaperLib.TitsSystem.mem_coxeterSystem_parabolic_singleton_iff T, Set.mem_union]
  constructor
  · rintro ⟨v, rfl | rfl, hg⟩
    · rw [T.bruhatCell_one] at hg; exact Or.inl hg
    · exact Or.inr hg
  · rintro (hg | hg)
    · refine ⟨1, Or.inl rfl, ?_⟩; rwa [T.bruhatCell_one]
    · exact ⟨s, Or.inr rfl, hg⟩

/-- Left multiplication of any Bruhat cell $B w B$ by a rank-one standard parabolic subgroup
$P_{\{s\}}$ equals $B w B \cup B(s w)B$. -/
theorem standardParabolic_singleton_mul_bruhatCell (s : T.simple) (w : T.WeylGroup) :
    (T.standardParabolic {s} : Set G) * T.bruhatCell w =
      T.bruhatCell w ∪ T.bruhatCell ((s : T.WeylGroup) * w) := by
  ext g
  rw [T.mem_standardParabolic_mul_bruhatCell_iff,
    ← PaperLib.TitsSystem.coxeterSystem_parabolic T, Set.mem_union]
  constructor
  · rintro ⟨v, hv, hg⟩
    rcases (PaperLib.TitsSystem.mem_coxeterSystem_parabolic_singleton_iff T s v).mp hv with
      rfl | rfl
    · exact Or.inl (by simpa only [one_mul] using hg)
    · exact Or.inr hg
  · rintro (hg | hg)
    · exact ⟨1, (PaperLib.TitsSystem.mem_coxeterSystem_parabolic_singleton_iff T s 1).mpr
        (Or.inl rfl), by simpa only [one_mul] using hg⟩
    · exact ⟨s, (PaperLib.TitsSystem.mem_coxeterSystem_parabolic_singleton_iff T s s).mpr
        (Or.inr rfl), hg⟩

/-- Exact subword Bruhat union
$P_{\{s_1\}} \cdots P_{\{s_m\}} B = \bigcup_{v \preceq \omega} B\,\mathrm{prod}(v)\,B$ for any
finite word $\omega$ of simple reflections in a Tits system. -/
theorem rankOneParabolicProd_mul_subgroupB (ω : List T.simple) :
    T.rankOneParabolicProd ω * (T.subgroupB : Set G) =
      ⋃ v : {v : List T.simple // v.Sublist ω},
        T.bruhatCell (T.coxeterSystem.wordProd v.val) := by
  induction ω with
  | nil =>
    rw [rankOneParabolicProd_nil, one_mul]; ext g
    simp only [Set.mem_iUnion, Subtype.exists, List.sublist_nil, exists_prop, exists_eq_left,
      CoxeterSystem.wordProd_nil, T.bruhatCell_one]
  | cons s ω ih =>
    rw [rankOneParabolicProd_cons, mul_assoc, ih, Set.mul_iUnion]; ext g
    simp only [Set.mem_iUnion, Subtype.exists, T.standardParabolic_singleton_mul_bruhatCell,
      Set.mem_union, List.sublist_cons_iff]
    constructor
    · rintro ⟨v, hv, hg | hg⟩
      · exact ⟨v, Or.inl hv, hg⟩
      · refine ⟨s :: v, Or.inr ⟨v, rfl, hv⟩, ?_⟩
        rwa [T.coxeterSystem.wordProd_cons, T.coxeterSystem_simple]
    · rintro ⟨v, hv | ⟨v', rfl, hv'⟩, hg⟩
      · exact ⟨v, hv, Or.inl hg⟩
      · refine ⟨v', hv', Or.inr ?_⟩
        rwa [T.coxeterSystem.wordProd_cons, T.coxeterSystem_simple] at hg

/-- Projecting $P_{\{s_1\}} \cdots P_{\{s_m\}} P_J$ to $G / P_J$ yields the disjoint union of the
parabolic Schubert cells $C_u^{P_J}$ over $u \in W^J$ lying in the left $W_J$-coset of a subword
product $\mathrm{prod}(v)$ ($v \preceq \omega$). -/
theorem image_mk_rankOneParabolicProd_mul_standardParabolic (J : Set T.simple)
    (ω : List T.simple) :
    (QuotientGroup.mk : G → G ⧸ T.standardParabolic J) ''
        (T.rankOneParabolicProd ω * (T.standardParabolic J : Set G)) =
      ⋃ u : {u : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J u ∧
          ∃ v : List T.simple, v.Sublist ω ∧
            u⁻¹ * T.coxeterSystem.wordProd v ∈ T.coxeterSystem.parabolic J},
        T.parabolicSchubertCell J u.val := by
  have hBP : (T.subgroupB : Set G) * (T.standardParabolic J : Set G) =
      (T.standardParabolic J : Set G) := by
    refine Set.Subset.antisymm ?_ fun p hp ↦ ⟨1, T.subgroupB.one_mem, p, hp, one_mul p⟩
    rintro _ ⟨b, hb, p, hp, rfl⟩
    exact (T.standardParabolic J).mul_mem (T.subgroupB_le_standardParabolic J hb) hp
  have himgP : ∀ w : T.WeylGroup,
      (QuotientGroup.mk : G → G ⧸ T.standardParabolic J) ''
        (T.bruhatCell w * (T.standardParabolic J : Set G)) =
        T.parabolicSchubertCell J w := by
    intro w; ext x
    simp only [Set.mem_image, mem_parabolicSchubertCell_iff]
    constructor
    · rintro ⟨_, ⟨h, hh, _, hp, rfl⟩, rfl⟩
      exact ⟨h, hh, QuotientGroup.eq.mpr (by rwa [inv_mul_cancel_left])⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h, ⟨h, hh, 1, (T.standardParabolic J).one_mem, mul_one h⟩, rfl⟩
  rw [← hBP, ← mul_assoc, T.rankOneParabolicProd_mul_subgroupB, Set.iUnion_mul, Set.image_iUnion]
  ext x
  simp only [Set.mem_iUnion, Subtype.exists, himgP]
  constructor
  · rintro ⟨v, hv, hx⟩
    let u := T.coxeterSystem.minimalCosetRep J (T.coxeterSystem.wordProd v)
    have hu : T.coxeterSystem.IsMinimalCosetRep J u :=
      T.coxeterSystem.isMinimalCosetRep_minimalCosetRep J _
    have hcoset : u⁻¹ * T.coxeterSystem.wordProd v ∈ T.coxeterSystem.parabolic J := by
      simpa [u] using inv_mem (T.coxeterSystem.inv_mul_minimalCosetRep_mem J _)
    refine ⟨u, ⟨hu, v, hv, hcoset⟩, ?_⟩
    rwa [T.parabolicSchubertCell_minimalCosetRep]
  · rintro ⟨u, ⟨-, v, hv, hcoset⟩, hx⟩
    exact ⟨v, hv,
      (T.parabolicSchubertCell_eq_iff J u (T.coxeterSystem.wordProd v)).mpr hcoset ▸ hx⟩

end TauCeti.TitsSystem

/-! ### Bruhat cells and inversion coordinates on complete flags $\mathrm{Fl}_n(K^n)$ -/

namespace Module.CompleteFlag

section GLBruhatCells

variable {K : Type*} [Field K] {n : ℕ}

private theorem perm_le_of_conj_unitriangular_mem_upperTriangular
    {w₁ w₂ : Equiv.Perm (Fin n)} {u : Matrix.GeneralLinearGroup (Fin n) K}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) K)
    (hb : (TauCeti.permutationGL (k := K) w₁)⁻¹ * u * TauCeti.permutationGL (k := K) w₂ ∈
      TauCeti.upperTriangularGroup (Fin n) K)
    (i : Fin n) :
    w₁.symm (w₂ i) ≤ i := by
  by_contra hlt
  have hij : i < w₁.symm (w₂ i) := not_le.mp hlt
  have hzero := (TauCeti.UpperTriangularGroup.mem_iff.mp hb) hij
  have hrew : (TauCeti.permutationGL (k := K) w₁)⁻¹ * u * TauCeti.permutationGL (k := K) w₂ =
      ((TauCeti.permutationGL (k := K) w₁)⁻¹ * u * TauCeti.permutationGL (k := K) w₁) *
        TauCeti.permutationGL (k := K) (w₁⁻¹ * w₂) := by
    rw [map_mul, map_inv]; group
  rw [hrew, TauCeti.coe_mul_permutationGL_apply,
    TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply] at hzero
  have hdiag : (u : Matrix (Fin n) (Fin n) K) (w₂ i) (w₂ i) = 1 :=
    (TauCeti.UpperUnitriangularGroup.mem_iff.mp hu).apply_diag (w₂ i)
  have h1 : (u : Matrix (Fin n) (Fin n) K) (w₁ (w₁.symm (w₂ i)))
      (w₁ ((w₁⁻¹ * w₂) i)) = 1 := by simpa using hdiag
  exact one_ne_zero (h1.symm.trans hzero)

variable (K) in
/-- The **Bruhat cell** in $\mathrm{Fl}_n(K^n)$ attached to $w \in \mathfrak{S}_n$, defined as the
image of `TauCeti.bruhatCell K w` under `Module.CompleteFlag.equivQuotientUpperTriangular`. -/
noncomputable def bruhatCell (w : Equiv.Perm (Fin n)) :
    Set (CompleteFlag K n (Fin n → K)) :=
  equivQuotientUpperTriangular '' TauCeti.bruhatCell K w

variable (K) in
/-- Definitional unfolding of `Module.CompleteFlag.bruhatCell` as the image of
`TauCeti.bruhatCell K w` under `Module.CompleteFlag.equivQuotientUpperTriangular`. -/
theorem bruhatCell_def (w : Equiv.Perm (Fin n)) :
    bruhatCell K w = equivQuotientUpperTriangular '' TauCeti.bruhatCell K w := rfl

/-- A complete flag $F \in \mathrm{Fl}_n(K^n)$ lies in `Module.CompleteFlag.bruhatCell K w` if
and only if its Borel coset lies in `TauCeti.bruhatCell K w`. -/
@[simp, grind =]
theorem mem_bruhatCell_iff {w : Equiv.Perm (Fin n)} {F : CompleteFlag K n (Fin n → K)} :
    F ∈ bruhatCell K w ↔ equivQuotientUpperTriangular.symm F ∈ TauCeti.bruhatCell K w := by
  rw [bruhatCell_def]
  exact ⟨by rintro ⟨q, hq, rfl⟩; simpa using hq,
    fun h ↦ ⟨_, h, Equiv.apply_symm_apply _ _⟩⟩

/-- Image characterization of membership in `Module.CompleteFlag.bruhatCell`. -/
theorem equivQuotientUpperTriangular_mem_bruhatCell_iff {w : Equiv.Perm (Fin n)}
    {q : Matrix.GeneralLinearGroup (Fin n) K ⧸ TauCeti.upperTriangularGroup (Fin n) K} :
    equivQuotientUpperTriangular q ∈ bruhatCell K w ↔ q ∈ TauCeti.bruhatCell K w := by simp

variable (K) in
/-- Every Bruhat cell in $\mathrm{Fl}_n(K^n)$ is nonempty. -/
theorem bruhatCell_nonempty (w : Equiv.Perm (Fin n)) :
    (bruhatCell K w).Nonempty :=
  ⟨equivQuotientUpperTriangular (TauCeti.unitriangularInversionGroupEquivBruhatCell K w 1),
    equivQuotientUpperTriangular_mem_bruhatCell_iff.mpr
      (TauCeti.unitriangularInversionGroupEquivBruhatCell K w 1).property⟩

variable (K) in
/-- Explicit coordinate parametrization of `Module.CompleteFlag.bruhatCell K w` by the space
`Finset.univ.inversions ⇑w.symm → K` of entries at the inversions of $w^{-1}$. -/
noncomputable def bruhatCellEquivFun (w : Equiv.Perm (Fin n)) :
    bruhatCell K w ≃ (Finset.univ.inversions ⇑w.symm → K) :=
  (Equiv.Set.image equivQuotientUpperTriangular (TauCeti.bruhatCell K w)
    equivQuotientUpperTriangular.injective).symm.trans
    ((TauCeti.unitriangularInversionGroupEquivBruhatCell K w).symm.trans
      (TauCeti.unitriangularInversionGroupEquivFun K w))

variable (K) in
/-- Definitional unfolding of `Module.CompleteFlag.bruhatCellEquivFun` as a composition of
equivalences. -/
theorem bruhatCellEquivFun_def (w : Equiv.Perm (Fin n)) :
    bruhatCellEquivFun K w =
      (Equiv.Set.image equivQuotientUpperTriangular (TauCeti.bruhatCell K w)
        equivQuotientUpperTriangular.injective).symm.trans
        ((TauCeti.unitriangularInversionGroupEquivBruhatCell K w).symm.trans
          (TauCeti.unitriangularInversionGroupEquivFun K w)) := rfl

/-- Explicit formula for the flag in $\mathrm{Fl}_n(K^n)$ associated to inversion coordinates
`c` by `(Module.CompleteFlag.bruhatCellEquivFun K w).symm`. -/
@[simp]
theorem coe_bruhatCellEquivFun_symm_apply (w : Equiv.Perm (Fin n))
    (c : Finset.univ.inversions ⇑w.symm → K) :
    ((bruhatCellEquivFun K w).symm c : CompleteFlag K n (Fin n → K)) =
      (((TauCeti.unitriangularInversionGroupEquivFun K w).symm c :
        Matrix.GeneralLinearGroup (Fin n) K) *
          TauCeti.permutationGL (k := K) w) • stdCompleteFlag K n := by
  change equivQuotientUpperTriangular
      ((TauCeti.unitriangularInversionGroupEquivBruhatCell K w
        ((TauCeti.unitriangularInversionGroupEquivFun K w).symm c) :
          Matrix.GeneralLinearGroup (Fin n) K ⧸ TauCeti.upperTriangularGroup (Fin n) K)) = _
  rw [TauCeti.coe_unitriangularInversionGroupEquivBruhatCell_apply,
    equivQuotientUpperTriangular_mk]

variable (K) in
/-- The inversion coordinate space `Finset.univ.inversions ⇑w.symm → K` parametrizing
`Module.CompleteFlag.bruhatCell K w` has $K$-dimension equal to the Coxeter length $\ell(w)$. -/
theorem finrank_inversionFun_eq_length (w : Equiv.Perm (Fin n)) :
    Module.finrank K (Finset.univ.inversions ⇑w.symm → K) =
      (TauCeti.permCoxeterSystem n).length w := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    ← (TauCeti.permCoxeterSystem n).length_inv, TauCeti.permCoxeterSystem_length_eq_card_inversion,
    Finset.inversions_univ, Equiv.Perm.coe_inv]

/-- Two Bruhat cells in $\mathrm{Fl}_n(K^n)$ are disjoint if and only if their indexing
permutations differ. -/
@[simp]
theorem disjoint_bruhatCell_iff {w₁ w₂ : Equiv.Perm (Fin n)} :
    Disjoint (bruhatCell K w₁) (bruhatCell K w₂) ↔ w₁ ≠ w₂ := by
  constructor
  · rintro h rfl
    obtain ⟨F, hF⟩ := bruhatCell_nonempty K w₁
    exact Set.disjoint_left.mp h hF hF
  · intro hne
    rw [Set.disjoint_left]
    intro F hF₁ hF₂
    rw [mem_bruhatCell_iff] at hF₁ hF₂
    obtain ⟨j₁, hj₁, hq₁⟩ := TauCeti.mem_bruhatCell_iff.mp hF₁
    obtain ⟨j₂, hj₂, hq₂⟩ := TauCeti.mem_bruhatCell_iff.mp hF₂
    have hmk : (QuotientGroup.mk ((j₁ : Matrix.GeneralLinearGroup (Fin n) K) *
        TauCeti.permutationGL (k := K) w₁) :
          Matrix.GeneralLinearGroup (Fin n) K ⧸ TauCeti.upperTriangularGroup (Fin n) K) =
        QuotientGroup.mk ((j₂ : Matrix.GeneralLinearGroup (Fin n) K) *
          TauCeti.permutationGL (k := K) w₂) := hq₁.trans hq₂.symm
    rw [QuotientGroup.eq] at hmk
    have hu₁ : j₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) K :=
      TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup w₁ hj₁
    have hu₂ : j₂ ∈ TauCeti.upperUnitriangularGroup (Fin n) K :=
      TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup w₂ hj₂
    have hu : j₁⁻¹ * j₂ ∈ TauCeti.upperUnitriangularGroup (Fin n) K := mul_mem (inv_mem hu₁) hu₂
    have hb₁ : (TauCeti.permutationGL (k := K) w₁)⁻¹ * (j₁⁻¹ * j₂) *
        TauCeti.permutationGL (k := K) w₂ ∈ TauCeti.upperTriangularGroup (Fin n) K := by
      convert hmk using 1; group
    have hb₂ : (TauCeti.permutationGL (k := K) w₂)⁻¹ * (j₁⁻¹ * j₂)⁻¹ *
        TauCeti.permutationGL (k := K) w₁ ∈ TauCeti.upperTriangularGroup (Fin n) K := by
      convert (TauCeti.upperTriangularGroup (Fin n) K).inv_mem hb₁ using 1; group
    refine hne (Equiv.ext fun i ↦ ?_)
    have hle₁ := perm_le_of_conj_unitriangular_mem_upperTriangular hu hb₁ i
    have hle₂ :=
      perm_le_of_conj_unitriangular_mem_upperTriangular (inv_mem hu) hb₂ (w₁.symm (w₂ i))
    have hsymm : w₁.symm (w₂ i) = i := le_antisymm hle₁ (by simpa using hle₂)
    exact (congrArg w₁ hsymm).symm.trans (w₁.apply_symm_apply (w₂ i))

variable (K n) in
/-- Distinct permutations $w_1, w_2 \in \mathfrak{S}_n$ index distinct Bruhat cells in
$\mathrm{Fl}_n(K^n)$. -/
theorem bruhatCell_injective :
    Function.Injective (bruhatCell K (n := n)) := by
  intro w₁ w₂ heq
  by_contra hne
  obtain ⟨F, hF⟩ := bruhatCell_nonempty K w₁
  exact Set.disjoint_left.mp (disjoint_bruhatCell_iff.mpr hne) hF (heq ▸ hF)

/-- Two Bruhat cells `bruhatCell K w₁` and `bruhatCell K w₂` in $\mathrm{Fl}_n(K^n)$ coincide if
and only if $w_1 = w_2$. -/
@[simp]
theorem bruhatCell_inj {w₁ w₂ : Equiv.Perm (Fin n)} :
    bruhatCell K w₁ = bruhatCell K w₂ ↔ w₁ = w₂ :=
  (bruhatCell_injective K n).eq_iff

variable (K n) in
/-- The Bruhat cells $\{C_w\}_{w \in \mathfrak{S}_n}$ in $\mathrm{Fl}_n(K^n)$ are pairwise
disjoint. -/
theorem pairwise_disjoint_bruhatCell :
    Pairwise (Function.onFun Disjoint (bruhatCell K (n := n))) :=
  fun _ _ hne ↦ disjoint_bruhatCell_iff.mpr hne

variable (K n) in
/-- The Bruhat cells $\{C_w\}_{w \in \mathfrak{S}_n}$ cover $\mathrm{Fl}_n(K^n)$. -/
theorem iUnion_bruhatCell_eq_univ :
    (⋃ w : Equiv.Perm (Fin n), bruhatCell K w) = Set.univ := by
  simp only [bruhatCell_def, ← Set.image_iUnion, TauCeti.iUnion_bruhatCell]
  exact Set.image_univ.trans (equivQuotientUpperTriangular (K := K) (n := n)).surjective.range_eq

/-- Over any field $K$, the complete flag set $\mathrm{Fl}_2(K^2)$ has at least two distinct
points. -/
scoped instance instNontrivialCompleteFlagTwo : Nontrivial (CompleteFlag K 2 (Fin 2 → K)) := by
  obtain ⟨F₁, hF₁⟩ := bruhatCell_nonempty K (1 : Equiv.Perm (Fin 2))
  obtain ⟨F₂, hF₂⟩ := bruhatCell_nonempty K (Equiv.swap (0 : Fin 2) 1)
  refine ⟨⟨F₁, F₂, fun h ↦ ?_⟩⟩
  have hswap : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  exact Set.disjoint_left.mp (disjoint_bruhatCell_iff.mpr hswap) hF₁ (h ▸ hF₂)

end GLBruhatCells

end Module.CompleteFlag

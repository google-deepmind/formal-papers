module

public import TauCeti.GroupTheory.TitsSystem.Coxeter
public import TauCeti.GroupTheory.TitsSystem.Parabolic.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem

/-!
# Weyl Chamber Geometry, Parabolic Gates, and Standard Apartments for Tits Systems

Given a Tits system $(G, B, N, S)$ (`TauCeti.TitsSystem`), the left coset space $G / B$
(`G ⧸ T.subgroupB`) carries Jacques Tits's intrinsic chamber building geometry: chambers are left
cosets $g B$, $J$-residues are fibers of $\pi_J : G / B \to G / P_J$, relative positions are
measured by the $W$-valued Weyl distance $\delta : (G / B) \times (G / B) \to W$, and the standard
apartment $\Sigma_0 = \{n B \mid n \in N\}$ embeds $W = N / (B \cap N)$ isometrically into $G / B$
without finiteness, commutativity, or algebraic-group hypotheses.

## Main definitions

- `PaperLib.TitsSystem.weylDist`, `PaperLib.TitsSystem.galleryDist`,
  `PaperLib.TitsSystem.IsPanelAdj`, `PaperLib.TitsSystem.residueProj`,
  `PaperLib.TitsSystem.chamberResidue`, `PaperLib.TitsSystem.standardApartment`: Weyl distance,
  gallery metric, $s$-adjacency, parabolic residue projections/fibers, and standard apartment.
- `PaperLib.TitsSystem.chamberGate`, `PaperLib.TitsSystem.apartmentEmbedding`,
  `PaperLib.TitsSystem.apartmentEquiv`: parabolic gate projections and standard apartment
  embedding/bijection.
- `PaperLib.glTitsSystemSimple`: $i$-th simple reflection of `TauCeti.glTitsSystem k n`.

## Main results

- `PaperLib.TitsSystem.weylDist_smul`, `PaperLib.TitsSystem.weylDist_eq_one_iff`,
  `PaperLib.TitsSystem.weylDist_symm`, `PaperLib.TitsSystem.coxeterSystem_parabolic`,
  `PaperLib.TitsSystem.residueProj_eq_iff_weylDist_mem`,
  `PaperLib.TitsSystem.mem_coxeterSystem_parabolic_singleton_iff`,
  `PaperLib.TitsSystem.residueProj_singleton_eq_iff`,
  `PaperLib.TitsSystem.isPanelAdj_iff_ne_and_residueProj_eq`,
  `PaperLib.TitsSystem.IsPanelAdj.weylDist_eq_mul_of_length_lt`,
  `PaperLib.TitsSystem.IsPanelAdj.weylDist_eq_mul_or_eq_of_length_lt`,
  `PaperLib.TitsSystem.exists_isPanelAdj_and_weylDist_eq_mul_of_length_lt`,
  `PaperLib.TitsSystem.galleryDist_triangle`: equivariance, parabolic/residue/panel criteria,
  gallery multiplication dichotomy, and metric axioms.
- `PaperLib.TitsSystem.bruhatCell_mul_bruhatCell_of_length_eq`,
  `PaperLib.TitsSystem.existsUnique_chamberGate`,
  `PaperLib.TitsSystem.weylDist_eq_mul_chamberGate`,
  `PaperLib.TitsSystem.weylDist_chamberGate_eq_minimalCosetRep`,
  `PaperLib.TitsSystem.galleryDist_eq_add_chamberGate`,
  `PaperLib.TitsSystem.galleryDist_chamberGate_lt_of_ne`,
  `PaperLib.TitsSystem.weylDist_apartmentEmbedding`,
  `PaperLib.TitsSystem.galleryDist_apartmentEmbedding`: length-additive cell multiplication, gate
  projections, Tits's gate law, and standard apartment Weyl isometry.
- `PaperLib.nontrivial_quotient_glTitsSystem`, `PaperLib.isPanelAdj_glTitsSystem_one_simpleRep`,
  `PaperLib.not_isPanelAdj_glTitsSystem_self`,
  `PaperLib.notMem_standardApartment_glTitsSystem_one_transvection`,
  `PaperLib.nontrivial_quotient_glTitsSystem_rat_one`,
  `PaperLib.chamber_witnesses_glTitsSystem_rat_one`: nontrivial $\mathrm{GL}_{n+1}(k)$ and
  $\mathrm{GL}_2(\mathbb{Q})$ witnesses.

## References

- J. Tits, *Buildings of Spherical Type and Finite BN-Pairs*, Lecture Notes in Mathematics 386,
  Springer, Berlin–Heidelberg, 1974 (DOI 10.1007/978-3-540-38349-9).
- N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Springer-Verlag, Berlin, 2002
  (ISBN 3-540-42650-7), Ch. IV, §2.
- P. Abramenko and K. S. Brown, *Buildings: Theory and Applications*, Graduate Texts in
  Mathematics 248, Springer, New York, 2008 (DOI 10.1007/978-0-387-78835-7).
* Kenta Suzuki, *Geometric characterization of the group law in the Weyl group*,
  arXiv:2503.19645 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace PaperLib.TitsSystem

open TauCeti

universe u

section ChamberGeometry

variable {G : Type u} [Group G] (T : TitsSystem G)

private theorem inv_mul_mem_bruhatCell_of_leftRel {x₁ x₂ y₁ y₂ : G}
    (hx : QuotientGroup.leftRel T.subgroupB x₁ x₂)
    (hy : QuotientGroup.leftRel T.subgroupB y₁ y₂) {w : T.WeylGroup}
    (h : x₁⁻¹ * y₁ ∈ T.bruhatCell w) : x₂⁻¹ * y₂ ∈ T.bruhatCell w := by
  have hx' : x₂⁻¹ * x₁ ∈ T.subgroupB := by
    simpa only [mul_inv_rev, inv_inv] using T.subgroupB.inv_mem (QuotientGroup.leftRel_apply.mp hx)
  have hy' : y₁⁻¹ * y₂ ∈ T.subgroupB := QuotientGroup.leftRel_apply.mp hy
  have hprod : (x₂⁻¹ * x₁) * (x₁⁻¹ * y₁) * (y₁⁻¹ * y₂) ∈ T.bruhatCell w := by
    rw [← T.bruhatCell_mul_subgroupB w, ← T.subgroupB_mul_bruhatCell w]
    exact Set.mul_mem_mul (Set.mul_mem_mul hx' h) hy'
  exact (by group : (x₂⁻¹ * x₁) * (x₁⁻¹ * y₁) * (y₁⁻¹ * y₂) = x₂⁻¹ * y₂) ▸ hprod

/-- The $W$-valued **Weyl distance** $\delta : (G / B) \times (G / B) \to W$ on `G ⧸ T.subgroupB`,
sending $(x B, y B)$ to the unique Weyl element $w \in W$ such that $x^{-1} y \in B w B$. -/
noncomputable def weylDist (c d : G ⧸ T.subgroupB) : T.WeylGroup :=
  Quotient.liftOn₂' c d (fun x y ↦ (T.existsUnique_mem_bruhatCell (x⁻¹ * y)).choose)
    fun x₁ y₁ x₂ y₂ hx hy ↦ (T.existsUnique_mem_bruhatCell (x₂⁻¹ * y₂)).unique
      (inv_mul_mem_bruhatCell_of_leftRel T hx hy
        (T.existsUnique_mem_bruhatCell (x₁⁻¹ * y₁)).choose_spec.1)
      (T.existsUnique_mem_bruhatCell (x₂⁻¹ * y₂)).choose_spec.1

/-- Definitional evaluation of `PaperLib.TitsSystem.weylDist` on coset representatives. -/
theorem weylDist_def (x y : G) :
    weylDist T (x : G ⧸ T.subgroupB) (y : G ⧸ T.subgroupB) =
      (T.existsUnique_mem_bruhatCell (x⁻¹ * y)).choose := (rfl)

/-- Defining characterization $\delta(x B, y B) = w \iff x^{-1} y \in C(w)$ of `weylDist`. -/
@[simp, grind =_]
theorem weylDist_eq_iff_mem_bruhatCell {x y : G} {w : T.WeylGroup} :
    weylDist T (x : G ⧸ T.subgroupB) (y : G ⧸ T.subgroupB) = w ↔ x⁻¹ * y ∈ T.bruhatCell w :=
  ⟨fun h ↦ h ▸ (T.existsUnique_mem_bruhatCell (x⁻¹ * y)).choose_spec.1,
    fun h ↦ ((T.existsUnique_mem_bruhatCell (x⁻¹ * y)).unique h
      (T.existsUnique_mem_bruhatCell (x⁻¹ * y)).choose_spec.1).symm⟩

/-- For any $x, y \in G$, $x^{-1} y$ lies in the Bruhat cell indexed by $\delta(x B, y B)$. -/
theorem mem_bruhatCell_weylDist (x y : G) :
    x⁻¹ * y ∈ T.bruhatCell (weylDist T (x : G ⧸ T.subgroupB) (y : G ⧸ T.subgroupB)) :=
  (weylDist_eq_iff_mem_bruhatCell T).mp rfl

/-- The Weyl distance from the base chamber $1 B$ to $n B$ ($n \in N$) is the Weyl class of $n$. -/
@[simp]
theorem weylDist_one_mk_coe (n : T.subgroupN) :
    weylDist T ((1 : G) : G ⧸ T.subgroupB) ((n : G) : G ⧸ T.subgroupB) = QuotientGroup.mk n := by
  rw [weylDist_eq_iff_mem_bruhatCell T, inv_one, one_mul, T.bruhatCell_mk]
  exact DoubleCoset.mem_doubleCoset_self _ _ _

/-- The natural-valued **gallery distance** $d_{\mathrm{gal}}(c, d) \coloneqq \ell(\delta(c, d))$
between chambers $c, d \in G / B$. -/
noncomputable def galleryDist (c d : G ⧸ T.subgroupB) : ℕ :=
  T.coxeterSystem.length (weylDist T c d)

/-- Definitional unfolding of `PaperLib.TitsSystem.galleryDist`. -/
theorem galleryDist_def (c d : G ⧸ T.subgroupB) :
    galleryDist T c d = T.coxeterSystem.length (weylDist T c d) := (rfl)

/-- `PaperLib.TitsSystem.galleryDist` agrees with word length in `T.simpleGenerators`. -/
theorem galleryDist_eq_wordLength (c d : G ⧸ T.subgroupB) :
    galleryDist T c d = T.simpleGenerators.wordLength (weylDist T c d) :=
  T.coxeterSystem_length (weylDist T c d)

/-- Gallery distance from $1 B$ to $n B$ ($n \in N$) equals the Coxeter length of $n(B \cap N)$. -/
@[simp]
theorem galleryDist_one_mk_coe (n : T.subgroupN) :
    galleryDist T ((1 : G) : G ⧸ T.subgroupB) ((n : G) : G ⧸ T.subgroupB) =
      T.coxeterSystem.length (QuotientGroup.mk n) := by rw [galleryDist, weylDist_one_mk_coe T]

/-- Panel **$s$-adjacency** $c \sim_s d$ on chambers $c, d \in G / B$ ($s \in S$), defined by
$\delta(c, d) = s$. -/
def IsPanelAdj (s : T.simple) (c d : G ⧸ T.subgroupB) : Prop := weylDist T c d = s

/-- Definitional unfolding of `PaperLib.TitsSystem.IsPanelAdj`. -/
theorem isPanelAdj_def (s : T.simple) (c d : G ⧸ T.subgroupB) :
    IsPanelAdj T s c d ↔ weylDist T c d = s := Iff.rfl

/-- Characterization of `PaperLib.TitsSystem.IsPanelAdj` as $\delta(c, d) = s$. -/
@[simp, grind =]
theorem isPanelAdj_iff {s : T.simple} {c d : G ⧸ T.subgroupB} :
    IsPanelAdj T s c d ↔ weylDist T c d = s := Iff.rfl

/-- The canonical $G$-equivariant quotient projection $\pi_J : G / B \to G / P_J$ ($g B \mapsto
g P_J$). -/
noncomputable def residueProj (J : Set T.simple) :
    G ⧸ T.subgroupB → G ⧸ T.standardParabolic J :=
  Quotient.map' id fun _ _ h ↦
    QuotientGroup.leftRel_apply.mpr
      (T.subgroupB_le_standardParabolic J (QuotientGroup.leftRel_apply.mp h))

/-- Definitional unfolding of `PaperLib.TitsSystem.residueProj`. -/
theorem residueProj_def (J : Set T.simple) :
    residueProj T J = Quotient.map' id fun _ _ h ↦
      QuotientGroup.leftRel_apply.mpr
        (T.subgroupB_le_standardParabolic J (QuotientGroup.leftRel_apply.mp h)) := (rfl)

/-- `PaperLib.TitsSystem.residueProj` sends the chamber $g B$ to $g P_J$. -/
@[simp, grind =]
theorem residueProj_mk (J : Set T.simple) (g : G) :
    residueProj T J (g : G ⧸ T.subgroupB) = (g : G ⧸ T.standardParabolic J) := (rfl)

/-- Left $G$-equivariance of `PaperLib.TitsSystem.residueProj`. -/
@[simp, grind =]
theorem residueProj_smul (J : Set T.simple) (g : G) (c : G ⧸ T.subgroupB) :
    residueProj T J (g • c) = g • residueProj T J c :=
  QuotientGroup.induction_on c fun _ ↦ (rfl)

/-- The canonical projection $\pi_J : G / B \to G / P_J$ is surjective. -/
theorem residueProj_surjective (J : Set T.simple) : Function.Surjective (residueProj T J) :=
  fun R ↦ QuotientGroup.induction_on R fun x ↦ ⟨(x : G ⧸ T.subgroupB), rfl⟩

/-- The **$J$-residue** $\mathrm{Res}_J(R) \coloneqq \pi_J^{-1}(\{R\}) \subseteq G / B$ associated
to $R \in G / P_J$. -/
noncomputable def chamberResidue (J : Set T.simple) (R : G ⧸ T.standardParabolic J) :
    Set (G ⧸ T.subgroupB) := residueProj T J ⁻¹' {R}

/-- Definitional unfolding of `PaperLib.TitsSystem.chamberResidue`. -/
theorem chamberResidue_def (J : Set T.simple) (R : G ⧸ T.standardParabolic J) :
    chamberResidue T J R = residueProj T J ⁻¹' {R} := (rfl)

/-- Membership in `chamberResidue T J R` means $\pi_J(c) = R$. -/
@[simp, grind =]
theorem mem_chamberResidue_iff {J : Set T.simple} {R : G ⧸ T.standardParabolic J}
    {c : G ⧸ T.subgroupB} : c ∈ chamberResidue T J R ↔ residueProj T J c = R := Iff.rfl

/-- Every $J$-residue $\mathrm{Res}_J(R) \subseteq G / B$ is nonempty. -/
theorem chamberResidue_nonempty (J : Set T.simple) (R : G ⧸ T.standardParabolic J) :
    (chamberResidue T J R).Nonempty :=
  let ⟨c, hc⟩ := residueProj_surjective T J R; ⟨c, hc⟩

/-- The **standard apartment** $\Sigma_0 \coloneqq \{n B \mid n \in N\} \subseteq G / B$. -/
def standardApartment : Set (G ⧸ T.subgroupB) :=
  Set.range fun n : T.subgroupN ↦ ((n : G) : G ⧸ T.subgroupB)

/-- Definitional unfolding of `PaperLib.TitsSystem.standardApartment`. -/
theorem standardApartment_def :
    standardApartment T = Set.range fun n : T.subgroupN ↦ ((n : G) : G ⧸ T.subgroupB) := (rfl)

/-- Membership in `standardApartment T` means representation by an element of `T.subgroupN`. -/
@[grind =]
theorem mem_standardApartment_iff {c : G ⧸ T.subgroupB} :
    c ∈ standardApartment T ↔ ∃ n : T.subgroupN, ((n : G) : G ⧸ T.subgroupB) = c := Iff.rfl

/-! ### Fundamental axioms of the Weyl distance and gallery metric -/

/-- Diagonal left $G$-invariance $\delta(g \cdot c, g \cdot d) = \delta(c, d)$ of `weylDist`. -/
@[simp, grind =]
theorem weylDist_smul (g : G) (c d : G ⧸ T.subgroupB) :
    weylDist T (g • c) (g • d) = weylDist T c d :=
  QuotientGroup.induction_on c fun x ↦ QuotientGroup.induction_on d fun y ↦ by
    rw [MulAction.Quotient.smul_coe, MulAction.Quotient.smul_coe, smul_eq_mul, smul_eq_mul,
      weylDist_eq_iff_mem_bruhatCell T, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact mem_bruhatCell_weylDist T x y

/-- Identity axiom $\delta(c, d) = 1 \iff c = d$ for `weylDist`. -/
@[simp]
theorem weylDist_eq_one_iff {c d : G ⧸ T.subgroupB} : weylDist T c d = 1 ↔ c = d :=
  QuotientGroup.induction_on c fun _ ↦ QuotientGroup.induction_on d fun _ ↦ by
    rw [weylDist_eq_iff_mem_bruhatCell T, T.bruhatCell_one, SetLike.mem_coe, QuotientGroup.eq]

/-- Reflexivity $\delta(c, c) = 1$ of `weylDist`. -/
@[simp, grind =]
theorem weylDist_self (c : G ⧸ T.subgroupB) : weylDist T c c = 1 :=
  (weylDist_eq_one_iff T).mpr rfl

/-- Inversion symmetry $\delta(d, c) = \delta(c, d)^{-1}$ of `weylDist`. -/
theorem weylDist_symm (c d : G ⧸ T.subgroupB) : weylDist T d c = (weylDist T c d)⁻¹ :=
  QuotientGroup.induction_on c fun x ↦ QuotientGroup.induction_on d fun y ↦ by
    rw [weylDist_eq_iff_mem_bruhatCell T, ← T.inv_bruhatCell, Set.mem_inv, mul_inv_rev, inv_inv]
    exact mem_bruhatCell_weylDist T x y

variable {T} in
/-- Panel $s$-adjacency is symmetric because every $s \in S$ satisfies $s^{-1} = s$. -/
theorem IsPanelAdj.symm {s : T.simple} {c d : G ⧸ T.subgroupB}
    (h : IsPanelAdj T s c d) : IsPanelAdj T s d c := by
  rw [isPanelAdj_iff T, weylDist_symm T, h, T.inv_simple s.property]

/-- Symmetry equivalence $c \sim_s d \iff d \sim_s c$ for panel $s$-adjacency. -/
theorem isPanelAdj_comm {s : T.simple} {c d : G ⧸ T.subgroupB} :
    IsPanelAdj T s c d ↔ IsPanelAdj T s d c := ⟨IsPanelAdj.symm, IsPanelAdj.symm⟩

variable {T} in
/-- Panel $s$-adjacency is irreflexive because $s \ne 1$ for every $s \in S$. -/
theorem IsPanelAdj.ne {s : T.simple} {c d : G ⧸ T.subgroupB}
    (h : IsPanelAdj T s c d) : c ≠ d := by
  rintro rfl
  exact T.simple_ne_one s.property (((isPanelAdj_iff T).mp h).symm.trans (weylDist_self T c))

variable {T} in
/-- Any two $s$-adjacent chambers have gallery distance $1$. -/
theorem IsPanelAdj.galleryDist_eq_one {s : T.simple} {c d : G ⧸ T.subgroupB}
    (h : IsPanelAdj T s c d) : galleryDist T c d = 1 := by
  rw [galleryDist, (isPanelAdj_iff T).mp h, T.coxeterSystem_length, T.wordLength_simple s.property]

/-- For a Tits system $T$, the Coxeter parabolic subgroup `T.coxeterSystem.parabolic J`
coincides with the subgroup generated by `J` in `T.WeylGroup`. -/
@[simp]
theorem coxeterSystem_parabolic (J : Set T.simple) :
    T.coxeterSystem.parabolic J = Subgroup.closure (Subtype.val '' J) := by
  refine le_antisymm ?_ ?_
  · rw [T.coxeterSystem.parabolic_le_iff]
    intro s hs; rw [T.coxeterSystem_simple]; exact Subgroup.subset_closure ⟨s, hs, rfl⟩
  · rw [Subgroup.closure_le, Set.image_subset_iff]
    intro s hs
    simpa only [Set.mem_preimage, SetLike.mem_coe, ← T.coxeterSystem_simple s] using
      T.coxeterSystem.simple_mem_parabolic hs

/-- Two chambers $c, d \in G / B$ satisfy $\pi_J(c) = \pi_J(d)$ iff $\delta(c, d) \in \langle J
\rangle$. -/
theorem residueProj_eq_iff_weylDist_mem_closure (J : Set T.simple) (c d : G ⧸ T.subgroupB) :
    residueProj T J c = residueProj T J d ↔
      weylDist T c d ∈ Subgroup.closure (Subtype.val '' J) :=
  QuotientGroup.induction_on c fun x ↦ QuotientGroup.induction_on d fun y ↦ by
    rw [residueProj_mk T, residueProj_mk T, QuotientGroup.eq,
      T.mem_standardParabolic_iff_of_mem_bruhatCell (mem_bruhatCell_weylDist T x y)]

/-- Two chambers $c, d \in G / B$ project to the same $J$-residue ($\pi_J(c) = \pi_J(d)$) iff
$\delta(c, d) \in W_J$ (`T.coxeterSystem.parabolic J`). -/
theorem residueProj_eq_iff_weylDist_mem (J : Set T.simple) (c d : G ⧸ T.subgroupB) :
    residueProj T J c = residueProj T J d ↔ weylDist T c d ∈ T.coxeterSystem.parabolic J := by
  rw [coxeterSystem_parabolic T, residueProj_eq_iff_weylDist_mem_closure T]

/-- For $s \in S$, the rank-one Coxeter parabolic subgroup $W_{\{s\}}$ equals $\{1, s\}$. -/
theorem mem_coxeterSystem_parabolic_singleton_iff (s : T.simple) (v : T.WeylGroup) :
    v ∈ T.coxeterSystem.parabolic ({s} : Set T.simple) ↔ v = 1 ∨ v = (s : T.WeylGroup) := by
  rw [coxeterSystem_parabolic T, Set.image_singleton]
  refine ⟨fun hv ↦ ?_, ?_⟩
  · induction hv using Subgroup.closure_induction with
    | mem x hx => exact Or.inr (Set.mem_singleton_iff.mp hx)
    | one => exact Or.inl rfl
    | mul _ _ _ _ ihx ihy =>
      rcases ihx with rfl | rfl <;> rcases ihy with rfl | rfl
      · exact Or.inl (one_mul 1)
      · exact Or.inr (one_mul _)
      · exact Or.inr (mul_one _)
      · exact Or.inl (T.simple_mul_simple_self s.property)
    | inv _ _ ih =>
      rcases ih with rfl | rfl
      · exact Or.inl inv_one
      · exact Or.inr (T.inv_simple s.property)
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.subset_closure (Set.mem_singleton _)

/-- Two chambers $c, d \in G / B$ share the same $s$-panel ($\pi_{\{s\}}(c) = \pi_{\{s\}}(d)$) iff
$\delta(c, d) \in \{1, s\}$. -/
theorem residueProj_singleton_eq_iff (s : T.simple) (c d : G ⧸ T.subgroupB) :
    residueProj T {s} c = residueProj T {s} d ↔ weylDist T c d = 1 ∨ weylDist T c d = s := by
  rw [residueProj_eq_iff_weylDist_mem T, mem_coxeterSystem_parabolic_singleton_iff T]

/-- Panel characterization of $s$-adjacency: $c \sim_s d \iff c \ne d \land \pi_{\{s\}}(c) =
\pi_{\{s\}}(d)$. -/
theorem isPanelAdj_iff_ne_and_residueProj_eq {s : T.simple} {c d : G ⧸ T.subgroupB} :
    IsPanelAdj T s c d ↔ c ≠ d ∧ residueProj T {s} c = residueProj T {s} d := by
  rw [isPanelAdj_iff T, residueProj_singleton_eq_iff T, Ne, ← weylDist_eq_one_iff T]
  exact ⟨fun h ↦ ⟨fun h1 ↦ T.simple_ne_one s.property (h.symm.trans h1), Or.inr h⟩,
    fun ⟨hne, h⟩ ↦ h.resolve_left hne⟩

variable {T} in
/-- **Simple-step gallery multiplication (length-increasing case)**: if $c \sim_s d$,
$\delta(d, e) = w$, and $\ell(w) < \ell(s w)$, then $\delta(c, e) = s w$. -/
theorem IsPanelAdj.weylDist_eq_mul_of_length_lt {s : T.simple}
    {c d e : G ⧸ T.subgroupB} (hcd : IsPanelAdj T s c d) {w : T.WeylGroup}
    (hde : weylDist T d e = w)
    (hlt : T.coxeterSystem.length w < T.coxeterSystem.length ((s : T.WeylGroup) * w)) :
    weylDist T c e = (s : T.WeylGroup) * w := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective d
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective e
  rw [isPanelAdj_iff T, weylDist_eq_iff_mem_bruhatCell T] at hcd
  rw [weylDist_eq_iff_mem_bruhatCell T] at hde ⊢
  rw [T.coxeterSystem_length, T.coxeterSystem_length] at hlt
  have hmul : (x⁻¹ * y) * (y⁻¹ * z) ∈ T.bruhatCell ((s : T.WeylGroup) * w) := by
    rw [← T.bruhatCell_mul_eq_of_wordLength_le s.property hlt.le]
    exact Set.mul_mem_mul hcd hde
  simpa only [mul_assoc, mul_inv_cancel_left] using hmul

variable {T} in
/-- **Simple-step gallery multiplication (length-decreasing dichotomy)**: if $c \sim_s d$,
$\delta(d, e) = w$, and $\ell(s w) < \ell(w)$, then $\delta(c, e) \in \{s w, w\}$. -/
theorem IsPanelAdj.weylDist_eq_mul_or_eq_of_length_lt {s : T.simple}
    {c d e : G ⧸ T.subgroupB} (hcd : IsPanelAdj T s c d) {w : T.WeylGroup}
    (hde : weylDist T d e = w)
    (hlt : T.coxeterSystem.length ((s : T.WeylGroup) * w) < T.coxeterSystem.length w) :
    weylDist T c e = (s : T.WeylGroup) * w ∨ weylDist T c e = w := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective d
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective e
  rw [isPanelAdj_iff T, weylDist_eq_iff_mem_bruhatCell T] at hcd
  rw [weylDist_eq_iff_mem_bruhatCell T] at hde
  rw [weylDist_eq_iff_mem_bruhatCell T, weylDist_eq_iff_mem_bruhatCell T]
  rw [T.coxeterSystem_length, T.coxeterSystem_length] at hlt
  have hmul : (x⁻¹ * y) * (y⁻¹ * z) ∈ T.bruhatCell ((s : T.WeylGroup) * w) ∪ T.bruhatCell w := by
    rw [← T.bruhatCell_mul_eq_union_of_wordLength_lt s.property hlt]
    exact Set.mul_mem_mul hcd hde
  simpa only [mul_assoc, mul_inv_cancel_left, Set.mem_union] using hmul

/-- **Gallery folding existence**: whenever $\delta(d, e) = w$ and $\ell(s w) < \ell(w)$, there
exists a chamber $c' \sim_s d$ such that $\delta(c', e) = s w$. -/
theorem exists_isPanelAdj_and_weylDist_eq_mul_of_length_lt (s : T.simple)
    (d e : G ⧸ T.subgroupB) {w : T.WeylGroup} (hde : weylDist T d e = w)
    (hlt : T.coxeterSystem.length ((s : T.WeylGroup) * w) < T.coxeterSystem.length w) :
    ∃ c' : G ⧸ T.subgroupB,
      IsPanelAdj T s c' d ∧ weylDist T c' e = (s : T.WeylGroup) * w := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective d
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective e
  rw [weylDist_eq_iff_mem_bruhatCell T] at hde
  rw [T.coxeterSystem_length, T.coxeterSystem_length] at hlt
  have hcell : T.bruhatCell w =
      T.bruhatCell (s : T.WeylGroup) * T.bruhatCell ((s : T.WeylGroup) * w) := by
    have h := T.bruhatCell_mul_eq_of_wordLength_le s.property (w := (s : T.WeylGroup) * w)
      (by rw [T.simple_mul_simple_cancel_left s.property]; exact hlt.le)
    rw [T.simple_mul_simple_cancel_left s.property] at h; exact h.symm
  rw [hcell] at hde
  obtain ⟨u, hu, v, hv, hyz⟩ := Set.mem_mul.mp hde
  refine ⟨((y * u : G) : G ⧸ T.subgroupB), ?_, ?_⟩
  · exact IsPanelAdj.symm
      ((isPanelAdj_iff T).mpr ((weylDist_eq_iff_mem_bruhatCell T).mpr (by simpa using hu)))
  · rw [weylDist_eq_iff_mem_bruhatCell T]
    have hv' : (y * u)⁻¹ * z = v := by
      calc (y * u)⁻¹ * z = u⁻¹ * (y⁻¹ * z) := by group
        _ = v := by rw [← hyz]; group
    rwa [hv']

/-- The gallery distance between two chambers vanishes iff they are equal. -/
@[simp]
theorem galleryDist_eq_zero_iff {c d : G ⧸ T.subgroupB} : galleryDist T c d = 0 ↔ c = d := by
  rw [galleryDist, T.coxeterSystem.length_eq_zero_iff, weylDist_eq_one_iff T]

/-- Reflexivity $d_{\mathrm{gal}}(c, c) = 0$ of gallery distance. -/
@[simp, grind =]
theorem galleryDist_self (c : G ⧸ T.subgroupB) : galleryDist T c c = 0 :=
  (galleryDist_eq_zero_iff T).mpr rfl

/-- Symmetry $d_{\mathrm{gal}}(c, d) = d_{\mathrm{gal}}(d, c)$ of gallery distance. -/
theorem galleryDist_comm (c d : G ⧸ T.subgroupB) : galleryDist T c d = galleryDist T d c := by
  rw [galleryDist, galleryDist, weylDist_symm T, T.coxeterSystem.length_inv]

/-- Left $G$-invariance of gallery distance on $G / B$. -/
@[simp, grind =]
theorem galleryDist_smul (g : G) (c d : G ⧸ T.subgroupB) :
    galleryDist T (g • c) (g • d) = galleryDist T c d := by
  rw [galleryDist, galleryDist, weylDist_smul T]

/-- **Triangle inequality for gallery distance**:
$d_{\mathrm{gal}}(c, e) \le d_{\mathrm{gal}}(c, d) + d_{\mathrm{gal}}(d, e)$ for all $c, d, e \in
G / B$. -/
theorem galleryDist_triangle (c d e : G ⧸ T.subgroupB) :
    galleryDist T c e ≤ galleryDist T c d + galleryDist T d e := by
  suffices key : ∀ n : ℕ, ∀ c d : G ⧸ T.subgroupB, galleryDist T c d = n →
      galleryDist T c e ≤ n + galleryDist T d e from key _ c d rfl
  intro n
  induction n with
  | zero => intro c d h0; rw [(galleryDist_eq_zero_iff T).mp h0, zero_add]
  | succ n ih =>
    intro c d hsucc
    have hne : weylDist T c d ≠ 1 := fun h1 ↦ by
      rw [galleryDist, h1, T.coxeterSystem.length_one] at hsucc
      exact Nat.succ_ne_zero n hsucc.symm
    obtain ⟨s, hdesc⟩ := T.coxeterSystem.exists_leftDescent_of_ne_one hne
    have hlen_s : T.coxeterSystem.length ((s : T.WeylGroup) * weylDist T c d) + 1 =
        T.coxeterSystem.length (weylDist T c d) := by
      simpa only [T.coxeterSystem_simple] using T.coxeterSystem.isLeftDescent_iff.mp hdesc
    obtain ⟨c', hc'c, hc'd⟩ := exists_isPanelAdj_and_weylDist_eq_mul_of_length_lt T s c d rfl
      (by omega)
    have hih := ih c' d (by rw [galleryDist, hc'd]; rw [galleryDist] at hsucc; omega)
    rcases T.coxeterSystem.length_simple_mul (weylDist T c' e) s with hinc | hdec
    · rw [T.coxeterSystem_simple] at hinc
      have hce := hc'c.symm.weylDist_eq_mul_of_length_lt (e := e) rfl (by omega)
      rw [galleryDist, hce, hinc, ← galleryDist]; omega
    · rw [T.coxeterSystem_simple] at hdec
      rcases hc'c.symm.weylDist_eq_mul_or_eq_of_length_lt (e := e) rfl (by omega) with hce | hce
      · rw [galleryDist, hce]; rw [galleryDist] at hih; omega
      · rw [galleryDist, hce, ← galleryDist]; omega

/-! ### Length-additive Bruhat cell multiplication, parabolic gates, and standard apartment -/

/-- **Length-additive Bruhat cell multiplication**: whenever $u, v \in W$ satisfy
$\ell(u v) = \ell(u) + \ell(v)$, the product of Bruhat cells satisfies $C(u) C(v) = C(u v)$. -/
theorem bruhatCell_mul_bruhatCell_of_length_eq {u v : T.WeylGroup}
    (h : T.coxeterSystem.length (u * v) =
      T.coxeterSystem.length u + T.coxeterSystem.length v) :
    T.bruhatCell u * T.bruhatCell v = T.bruhatCell (u * v) := by
  suffices key : ∀ n : ℕ, ∀ v : T.WeylGroup, T.coxeterSystem.length v = n →
      T.coxeterSystem.length (u * v) = T.coxeterSystem.length u + n →
      T.bruhatCell u * T.bruhatCell v = T.bruhatCell (u * v) from key _ v rfl h
  intro n
  induction n with
  | zero =>
    intro v hv _
    rw [T.coxeterSystem.length_eq_zero_iff.mp hv, mul_one, T.bruhatCell_one,
      T.bruhatCell_mul_subgroupB]
  | succ n ih =>
    intro v hv huv
    have hv1 : v ≠ 1 := fun h1 ↦ by
      rw [h1, T.coxeterSystem.length_one] at hv; exact Nat.succ_ne_zero n hv.symm
    obtain ⟨s, hdesc⟩ := T.coxeterSystem.exists_rightDescent_of_ne_one hv1
    have hvs : T.coxeterSystem.length (v * (s : T.WeylGroup)) + 1 = T.coxeterSystem.length v := by
      simpa only [T.coxeterSystem_simple] using T.coxeterSystem.isRightDescent_iff.mp hdesc
    have hv'len : T.coxeterSystem.length (v * (s : T.WeylGroup)) = n := by omega
    have hv_eq : v = v * (s : T.WeylGroup) * (s : T.WeylGroup) :=
      (T.simple_mul_simple_cancel_right v s.property).symm
    have huv'_le : T.coxeterSystem.length (u * (v * (s : T.WeylGroup)) * (s : T.WeylGroup)) ≤
        T.coxeterSystem.length (u * (v * (s : T.WeylGroup))) + 1 := by
      simpa only [T.coxeterSystem_length] using
        T.wordLength_mul_simple_le (u * (v * (s : T.WeylGroup))) s.property
    have huv'_ge : T.coxeterSystem.length (u * (v * (s : T.WeylGroup))) ≤
        T.coxeterSystem.length u + n :=
      hv'len ▸ T.coxeterSystem.length_mul_le u (v * (s : T.WeylGroup))
    have huv_eq : u * v = u * (v * (s : T.WeylGroup)) * (s : T.WeylGroup) := by
      conv_lhs => rw [hv_eq]
      exact (mul_assoc u (v * (s : T.WeylGroup)) (s : T.WeylGroup)).symm
    have huv' : T.coxeterSystem.length (u * (v * (s : T.WeylGroup))) =
        T.coxeterSystem.length u + n := by rw [huv_eq] at huv; omega
    have hv_cell : T.bruhatCell v =
        T.bruhatCell (v * (s : T.WeylGroup)) * T.bruhatCell (s : T.WeylGroup) := by
      conv_lhs => rw [hv_eq]
      exact (T.bruhatCell_mul_eq_of_wordLength_le_right (v * (s : T.WeylGroup)) s.property
        (by rw [← T.coxeterSystem_length, ← T.coxeterSystem_length, ← hv_eq]; omega)).symm
    rw [hv_cell, ← mul_assoc, ih (v * (s : T.WeylGroup)) hv'len huv', huv_eq]
    exact T.bruhatCell_mul_eq_of_wordLength_le_right (u * (v * (s : T.WeylGroup))) s.property
      (by rw [← T.coxeterSystem_length, ← T.coxeterSystem_length, ← huv_eq]; omega)

/-- **Existence and uniqueness of gates in parabolic residues**: for any $J \subseteq S$, $R \in
G / P_J$, and $c \in G / B$, there exists a unique chamber $g_0 \in \mathrm{Res}_J(R)$ with
$\delta(c, g_0) \in W^J$. -/
theorem existsUnique_chamberGate (J : Set T.simple) (R : G ⧸ T.standardParabolic J)
    (c : G ⧸ T.subgroupB) :
    ∃! g₀ : G ⧸ T.subgroupB,
      g₀ ∈ chamberResidue T J R ∧ T.coxeterSystem.IsMinimalCosetRep J (weylDist T c g₀) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective R
  obtain ⟨⟨u, v₀⟩, ⟨hu, hv₀, hw⟩, _⟩ := T.coxeterSystem.existsUnique_isMinimalCosetRep_mul J
    (weylDist T (x : G ⧸ T.subgroupB) (y : G ⧸ T.subgroupB))
  have hxy : x⁻¹ * y ∈ T.bruhatCell u * T.bruhatCell v₀ := by
    rw [bruhatCell_mul_bruhatCell_of_length_eq T
        (T.coxeterSystem.length_mul_of_isMinimalCosetRep hu hv₀), ← hw]
    exact mem_bruhatCell_weylDist T x y
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hxy
  have hbP : b ∈ T.standardParabolic J :=
    T.bruhatCell_subset_standardParabolic_of_mem_closure (coxeterSystem_parabolic T J ▸ hv₀) hb
  refine ⟨((x * a : G) : G ⧸ T.subgroupB), ⟨?_, ?_⟩, ?_⟩
  · rw [mem_chamberResidue_iff T, residueProj_mk T, QuotientGroup.eq]
    have hxa : (x * a)⁻¹ * y = b := by
      calc (x * a)⁻¹ * y = a⁻¹ * (x⁻¹ * y) := by group
        _ = b := by rw [← hab]; group
    rwa [hxa]
  · rwa [(weylDist_eq_iff_mem_bruhatCell T).mpr (by simpa only [inv_mul_cancel_left] using ha)]
  · rintro g' ⟨hg'R, hg'min⟩
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective g'
    have hproj : residueProj T J (z : G ⧸ T.subgroupB) =
        residueProj T J ((x * a : G) : G ⧸ T.subgroupB) := by
      rw [(mem_chamberResidue_iff T).mp hg'R, residueProj_mk T, QuotientGroup.eq]
      have hyxa : y⁻¹ * (x * a) = b⁻¹ := by
        calc y⁻¹ * (x * a) = (x⁻¹ * y)⁻¹ * a := by group
          _ = b⁻¹ := by rw [← hab]; group
      rw [hyxa]; exact (T.standardParabolic J).inv_mem hbP
    have hv : weylDist T ((x * a : G) : G ⧸ T.subgroupB) (z : G ⧸ T.subgroupB) ∈
        T.coxeterSystem.parabolic J :=
      (residueProj_eq_iff_weylDist_mem T J _ _).mp hproj.symm
    let v := weylDist T ((x * a : G) : G ⧸ T.subgroupB) (z : G ⧸ T.subgroupB)
    have hxz_cell : x⁻¹ * z ∈ T.bruhatCell (u * v) := by
      rw [← bruhatCell_mul_bruhatCell_of_length_eq T
        (T.coxeterSystem.length_mul_of_isMinimalCosetRep hu hv)]
      exact (by group : a * ((x * a)⁻¹ * z) = x⁻¹ * z) ▸
        Set.mul_mem_mul ha (mem_bruhatCell_weylDist T (x * a) z)
    have hu' : weylDist T (x : G ⧸ T.subgroupB) (z : G ⧸ T.subgroupB) = u * v :=
      (weylDist_eq_iff_mem_bruhatCell T).mpr hxz_cell
    have hcoset : u⁻¹ * (u * v) ∈ T.coxeterSystem.parabolic J := by
      simpa only [inv_mul_cancel_left] using hv
    have heq_u : u = u * v := hu.eq_of_inv_mul_mem T.coxeterSystem (hu' ▸ hg'min) hcoset
    exact ((weylDist_eq_one_iff T).mp (mul_left_cancel (heq_u.symm.trans (mul_one u).symm))).symm

/-- The **gate** $g_R(c) \in \mathrm{Res}_J(R)$ of $R \in G / P_J$ with respect to $c \in G / B$. -/
noncomputable def chamberGate (J : Set T.simple) (R : G ⧸ T.standardParabolic J)
    (c : G ⧸ T.subgroupB) : G ⧸ T.subgroupB :=
  (existsUnique_chamberGate T J R c).choose

/-- Definitional unfolding of `PaperLib.TitsSystem.chamberGate`. -/
theorem chamberGate_def (J : Set T.simple) (R : G ⧸ T.standardParabolic J)
    (c : G ⧸ T.subgroupB) :
    chamberGate T J R c = (existsUnique_chamberGate T J R c).choose := (rfl)

/-- `chamberGate T J R c` lies in `chamberResidue T J R`. -/
theorem chamberGate_mem_chamberResidue (J : Set T.simple) (R : G ⧸ T.standardParabolic J)
    (c : G ⧸ T.subgroupB) : chamberGate T J R c ∈ chamberResidue T J R :=
  (existsUnique_chamberGate T J R c).choose_spec.1.1

/-- Projecting `chamberGate T J R c` along $\pi_J$ recovers $R$. -/
@[simp, grind =]
theorem residueProj_chamberGate (J : Set T.simple) (R : G ⧸ T.standardParabolic J)
    (c : G ⧸ T.subgroupB) : residueProj T J (chamberGate T J R c) = R :=
  (mem_chamberResidue_iff T).mp (chamberGate_mem_chamberResidue T J R c)

/-- The Weyl distance $\delta(c, g_R(c))$ is a minimal coset representative in $W^J$. -/
theorem isMinimalCosetRep_weylDist_chamberGate (J : Set T.simple)
    (R : G ⧸ T.standardParabolic J) (c : G ⧸ T.subgroupB) :
    T.coxeterSystem.IsMinimalCosetRep J (weylDist T c (chamberGate T J R c)) :=
  (existsUnique_chamberGate T J R c).choose_spec.1.2

/-- Uniqueness characterization of `PaperLib.TitsSystem.chamberGate`. -/
theorem eq_chamberGate_iff {J : Set T.simple} {R : G ⧸ T.standardParabolic J}
    {c g₀ : G ⧸ T.subgroupB} :
    g₀ = chamberGate T J R c ↔
      g₀ ∈ chamberResidue T J R ∧ T.coxeterSystem.IsMinimalCosetRep J (weylDist T c g₀) :=
  ⟨fun h ↦ h ▸ (existsUnique_chamberGate T J R c).choose_spec.1,
    (existsUnique_chamberGate T J R c).choose_spec.2 g₀⟩

/-- If $c \in \mathrm{Res}_J(R)$, then its gate in $R$ is $c$ itself. -/
@[simp]
theorem chamberGate_of_mem_chamberResidue {J : Set T.simple} {R : G ⧸ T.standardParabolic J}
    {c : G ⧸ T.subgroupB} (hc : c ∈ chamberResidue T J R) : chamberGate T J R c = c := by
  symm; rw [eq_chamberGate_iff T, weylDist_self T]
  exact ⟨hc, T.coxeterSystem.isMinimalCosetRep_one J⟩

/-- Left $G$-equivariance $g_{g \cdot R}(g \cdot c) = g \cdot g_R(c)$ of `chamberGate`. -/
@[simp, grind =]
theorem chamberGate_smul (J : Set T.simple) (g : G) (R : G ⧸ T.standardParabolic J)
    (c : G ⧸ T.subgroupB) : chamberGate T J (g • R) (g • c) = g • chamberGate T J R c := by
  symm
  rw [eq_chamberGate_iff T, mem_chamberResidue_iff T, residueProj_smul T,
    residueProj_chamberGate T, weylDist_smul T]
  exact ⟨rfl, isMinimalCosetRep_weylDist_chamberGate T J R c⟩

/-- **Tits's multiplicative gate formula**: for every $c \in G / B$ and $d \in \mathrm{Res}_J(R)$,
$\delta(c, d) = \delta(c, g_R(c)) \cdot \delta(g_R(c), d)$. -/
theorem weylDist_eq_mul_chamberGate {J : Set T.simple} {R : G ⧸ T.standardParabolic J}
    (c : G ⧸ T.subgroupB) {d : G ⧸ T.subgroupB} (hd : d ∈ chamberResidue T J R) :
    weylDist T c d =
      weylDist T c (chamberGate T J R c) * weylDist T (chamberGate T J R c) d := by
  have hu := isMinimalCosetRep_weylDist_chamberGate T J R c
  have hv : weylDist T (chamberGate T J R c) d ∈ T.coxeterSystem.parabolic J :=
    (residueProj_eq_iff_weylDist_mem T J _ _).mp
      ((residueProj_chamberGate T J R c).trans ((mem_chamberResidue_iff T).mp hd).symm)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (chamberGate T J R (x : G ⧸ T.subgroupB))
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective d
  rw [← hy] at hu hv ⊢
  rw [weylDist_eq_iff_mem_bruhatCell T,
    ← bruhatCell_mul_bruhatCell_of_length_eq T
      (T.coxeterSystem.length_mul_of_isMinimalCosetRep hu hv)]
  exact (by group : (x⁻¹ * y) * (y⁻¹ * z) = x⁻¹ * z) ▸
    Set.mul_mem_mul (mem_bruhatCell_weylDist T x y) (mem_bruhatCell_weylDist T y z)

/-- For every $d \in \mathrm{Res}_J(R)$, $\delta(c, g_R(c))$ equals the minimal left-coset
representative of $\delta(c, d)$ modulo $W_J$. -/
theorem weylDist_chamberGate_eq_minimalCosetRep {J : Set T.simple}
    {R : G ⧸ T.standardParabolic J} (c : G ⧸ T.subgroupB) {d : G ⧸ T.subgroupB}
    (hd : d ∈ chamberResidue T J R) :
    weylDist T c (chamberGate T J R c) =
      T.coxeterSystem.minimalCosetRep J (weylDist T c d) := by
  have hu := isMinimalCosetRep_weylDist_chamberGate T J R c
  have hv : weylDist T (chamberGate T J R c) d ∈ T.coxeterSystem.parabolic J :=
    (residueProj_eq_iff_weylDist_mem T J _ _).mp
      ((residueProj_chamberGate T J R c).trans ((mem_chamberResidue_iff T).mp hd).symm)
  refine T.coxeterSystem.eq_minimalCosetRep_iff.mpr ⟨hu, ?_⟩
  have hcancel : (weylDist T c d)⁻¹ * weylDist T c (chamberGate T J R c) =
      (weylDist T (chamberGate T J R c) d)⁻¹ := by
    rw [weylDist_eq_mul_chamberGate T c hd]; group
  exact hcancel ▸ inv_mem hv

/-- **Gallery length additivity through the gate**: for every $c \in G / B$ and $d \in
\mathrm{Res}_J(R)$, $d_{\mathrm{gal}}(c, d) = d_{\mathrm{gal}}(c, g_R(c)) +
d_{\mathrm{gal}}(g_R(c), d)$. -/
theorem galleryDist_eq_add_chamberGate {J : Set T.simple} {R : G ⧸ T.standardParabolic J}
    (c : G ⧸ T.subgroupB) {d : G ⧸ T.subgroupB} (hd : d ∈ chamberResidue T J R) :
    galleryDist T c d =
      galleryDist T c (chamberGate T J R c) + galleryDist T (chamberGate T J R c) d := by
  have hu := isMinimalCosetRep_weylDist_chamberGate T J R c
  have hv : weylDist T (chamberGate T J R c) d ∈ T.coxeterSystem.parabolic J :=
    (residueProj_eq_iff_weylDist_mem T J _ _).mp
      ((residueProj_chamberGate T J R c).trans ((mem_chamberResidue_iff T).mp hd).symm)
  rw [galleryDist, weylDist_eq_mul_chamberGate T c hd,
    T.coxeterSystem.length_mul_of_isMinimalCosetRep hu hv, ← galleryDist, ← galleryDist]

/-- For $d \in \mathrm{Res}_J(R)$, $d_{\mathrm{gal}}(c, g_R(c)) \le d_{\mathrm{gal}}(c, d)$. -/
theorem galleryDist_chamberGate_le {J : Set T.simple} {R : G ⧸ T.standardParabolic J}
    (c : G ⧸ T.subgroupB) {d : G ⧸ T.subgroupB} (hd : d ∈ chamberResidue T J R) :
    galleryDist T c (chamberGate T J R c) ≤ galleryDist T c d := by
  rw [galleryDist_eq_add_chamberGate T c hd]; exact Nat.le_add_right _ _

/-- **Strict gallery-distance minimality of the gate**: for every $d \in \mathrm{Res}_J(R)$ with
$d \ne g_R(c)$, $d_{\mathrm{gal}}(c, g_R(c)) < d_{\mathrm{gal}}(c, d)$. -/
theorem galleryDist_chamberGate_lt_of_ne {J : Set T.simple} {R : G ⧸ T.standardParabolic J}
    {c d : G ⧸ T.subgroupB} (hd : d ∈ chamberResidue T J R) (hne : d ≠ chamberGate T J R c) :
    galleryDist T c (chamberGate T J R c) < galleryDist T c d := by
  have hpos : 0 < galleryDist T (chamberGate T J R c) d :=
    Nat.pos_of_ne_zero (mt (galleryDist_eq_zero_iff T).mp hne.symm)
  rw [galleryDist_eq_add_chamberGate T c hd]; omega

/-- The canonical **standard apartment embedding** $\alpha_0 : W \hookrightarrow G / B$ sending
$\dot{w}(B \cap N)$ ($\dot{w} \in N$) to $\dot{w} B \in G / B$. -/
def apartmentEmbedding : T.WeylGroup ↪ G ⧸ T.subgroupB where
  toFun w := Quotient.liftOn' w (fun n : T.subgroupN ↦ ((n : G) : G ⧸ T.subgroupB))
    fun n₁ n₂ h ↦ QuotientGroup.eq.mpr
      ((T.mem_intersection (n₁⁻¹ * n₂)).mp (QuotientGroup.leftRel_apply.mp h))
  inj' u v h := by
    obtain ⟨n₁, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨n₂, rfl⟩ := QuotientGroup.mk_surjective v
    exact QuotientGroup.eq.mpr ((T.mem_intersection (n₁⁻¹ * n₂)).mpr (QuotientGroup.eq.mp h))

/-- Definitional evaluation of `PaperLib.TitsSystem.apartmentEmbedding`. -/
theorem apartmentEmbedding_def (w : T.WeylGroup) :
    apartmentEmbedding T w =
      Quotient.liftOn' w (fun n : T.subgroupN ↦ ((n : G) : G ⧸ T.subgroupB))
        (fun n₁ n₂ h ↦ QuotientGroup.eq.mpr
          ((T.mem_intersection (n₁⁻¹ * n₂)).mp (QuotientGroup.leftRel_apply.mp h))) := (rfl)

/-- `apartmentEmbedding T` sends the Weyl class of $n \in N$ to $n B \in G / B$. -/
@[simp, grind =]
theorem apartmentEmbedding_mk (n : T.subgroupN) :
    apartmentEmbedding T (QuotientGroup.mk n) = ((n : G) : G ⧸ T.subgroupB) := (rfl)

/-- `apartmentEmbedding T` sends $1 \in W$ to the base chamber $1 B$. -/
@[simp, grind =]
theorem apartmentEmbedding_one : apartmentEmbedding T 1 = ((1 : G) : G ⧸ T.subgroupB) :=
  apartmentEmbedding_mk T 1

/-- Every chamber `apartmentEmbedding T w` belongs to `standardApartment T`. -/
theorem apartmentEmbedding_mem_standardApartment (w : T.WeylGroup) :
    apartmentEmbedding T w ∈ standardApartment T :=
  let ⟨n, hn⟩ := QuotientGroup.mk_surjective w; ⟨n, hn ▸ rfl⟩

/-- The range of `PaperLib.TitsSystem.apartmentEmbedding` equals `standardApartment T`. -/
@[simp]
theorem range_apartmentEmbedding : Set.range (apartmentEmbedding T) = standardApartment T := by
  ext c; rw [Set.mem_range, mem_standardApartment_iff T]
  exact ⟨fun ⟨w, hw⟩ ↦ by obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w; exact ⟨n, hw⟩,
    fun ⟨n, hn⟩ ↦ ⟨QuotientGroup.mk n, hn⟩⟩

/-- Canonical bijection $W \xrightarrow{\sim} \Sigma_0$ onto `standardApartment T`. -/
noncomputable def apartmentEquiv : T.WeylGroup ≃ standardApartment T :=
  Equiv.ofBijective
    (fun w ↦ ⟨apartmentEmbedding T w, apartmentEmbedding_mem_standardApartment T w⟩)
    ⟨fun _ _ h ↦ (apartmentEmbedding T).injective (congrArg Subtype.val h),
      fun ⟨_, hc⟩ ↦ let ⟨n, hn⟩ := (mem_standardApartment_iff T).mp hc
        ⟨QuotientGroup.mk n, Subtype.ext hn⟩⟩

/-- Definitional unfolding of `PaperLib.TitsSystem.apartmentEquiv`. -/
theorem apartmentEquiv_def (w : T.WeylGroup) :
    apartmentEquiv T w = ⟨apartmentEmbedding T w, apartmentEmbedding_mem_standardApartment T w⟩ :=
  (rfl)

/-- Coercing `apartmentEquiv T w` to `G ⧸ T.subgroupB` yields `apartmentEmbedding T w`. -/
@[simp, grind =]
theorem coe_apartmentEquiv_apply (w : T.WeylGroup) :
    (apartmentEquiv T w : G ⧸ T.subgroupB) = apartmentEmbedding T w := (rfl)

/-- `(apartmentEquiv T).symm` sends $n B \in \Sigma_0$ ($n \in N$) to the Weyl class of $n$. -/
@[simp]
theorem apartmentEquiv_symm_mk (n : T.subgroupN)
    (hn : ((n : G) : G ⧸ T.subgroupB) ∈ standardApartment T) :
    (apartmentEquiv T).symm ⟨((n : G) : G ⧸ T.subgroupB), hn⟩ = QuotientGroup.mk n :=
  (apartmentEquiv T).symm_apply_eq.mpr (Subtype.ext (by simp))

/-- **Exact Weyl-distance isometry on the standard apartment**:
$\delta(\alpha_0(u), \alpha_0(v)) = u^{-1} v$ for all $u, v \in W$. -/
@[simp, grind =]
theorem weylDist_apartmentEmbedding (u v : T.WeylGroup) :
    weylDist T (apartmentEmbedding T u) (apartmentEmbedding T v) = u⁻¹ * v := by
  obtain ⟨n₁, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨n₂, rfl⟩ := QuotientGroup.mk_surjective v
  rw [apartmentEmbedding_mk T, apartmentEmbedding_mk T, ← QuotientGroup.mk_inv,
    ← QuotientGroup.mk_mul, weylDist_eq_iff_mem_bruhatCell T, T.bruhatCell_mk]
  exact DoubleCoset.mem_doubleCoset_self _ _ _

/-- **Exact gallery-distance isometry on the standard apartment**:
$d_{\mathrm{gal}}(\alpha_0(u), \alpha_0(v)) = \ell(u^{-1} v)$ for all $u, v \in W$. -/
@[simp, grind =]
theorem galleryDist_apartmentEmbedding (u v : T.WeylGroup) :
    galleryDist T (apartmentEmbedding T u) (apartmentEmbedding T v) =
      T.coxeterSystem.length (u⁻¹ * v) := by
  rw [galleryDist, weylDist_apartmentEmbedding T]

end ChamberGeometry

end PaperLib.TitsSystem

namespace PaperLib

open TauCeti

section GLWitnesses

variable (k : Type*) [Field k] [Nontrivial kˣ]

/-- The $i$-th simple reflection of `TauCeti.glTitsSystem k n` in `(glTitsSystem k n).simple`. -/
noncomputable def glTitsSystemSimple (n : ℕ) (i : Fin n) : (glTitsSystem k n).simple :=
  ⟨QuotientGroup.mk (glTitsSystemSimpleRep k n i), by rw [glTitsSystem_simple]; exact ⟨i, rfl⟩⟩

/-- Coercion of `PaperLib.glTitsSystemSimple k n i` to `(glTitsSystem k n).WeylGroup` is the Weyl
class of `TauCeti.glTitsSystemSimpleRep k n i`. -/
@[simp]
theorem coe_glTitsSystemSimple (n : ℕ) (i : Fin n) :
    (glTitsSystemSimple k n i : (glTitsSystem k n).WeylGroup) =
      QuotientGroup.mk (glTitsSystemSimpleRep k n i) := (rfl)

/-- Whenever $n \ge 1$ and $|k^\times| \ge 2$, the chamber space $\mathrm{GL}_{n+1}(k) / B$ of
`TauCeti.glTitsSystem k n` is nontrivial. -/
theorem nontrivial_quotient_glTitsSystem (n : ℕ) [NeZero n] :
    Nontrivial
      (Matrix.GeneralLinearGroup (Fin (n + 1)) k ⧸ (glTitsSystem k n).subgroupB) := by
  let T := glTitsSystem k n
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  refine ⟨⟨((1 : Matrix.GeneralLinearGroup (Fin (n + 1)) k) : _ ⧸ T.subgroupB),
    ((glTitsSystemSimpleRep k n i₀ : Matrix.GeneralLinearGroup (Fin (n + 1)) k) :
      _ ⧸ T.subgroupB), fun h ↦ ?_⟩⟩
  have hmem : (glTitsSystemSimpleRep k n i₀ : Matrix.GeneralLinearGroup (Fin (n + 1)) k) ∈
      T.subgroupB := by simpa only [inv_one, one_mul] using QuotientGroup.eq.mp h
  have h1 : (glTitsSystemSimple k n i₀ : T.WeylGroup) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ((T.mem_intersection _).mpr hmem)
  exact T.simple_ne_one (glTitsSystemSimple k n i₀).property h1

/-- Positive panel-adjacency witness on $\mathrm{GL}_{n+1}(k) / B$: $1 B \sim_{s_i} \dot{s}_i B$. -/
theorem isPanelAdj_glTitsSystem_one_simpleRep (n : ℕ) (i : Fin n) :
    PaperLib.TitsSystem.IsPanelAdj (glTitsSystem k n) (glTitsSystemSimple k n i)
      ((1 : Matrix.GeneralLinearGroup (Fin (n + 1)) k) :
        Matrix.GeneralLinearGroup (Fin (n + 1)) k ⧸ (glTitsSystem k n).subgroupB)
      ((glTitsSystemSimpleRep k n i : Matrix.GeneralLinearGroup (Fin (n + 1)) k) :
        Matrix.GeneralLinearGroup (Fin (n + 1)) k ⧸ (glTitsSystem k n).subgroupB) := by
  rw [PaperLib.TitsSystem.isPanelAdj_iff, PaperLib.TitsSystem.weylDist_one_mk_coe,
    coe_glTitsSystemSimple]

/-- Negative panel-adjacency witness on $\mathrm{GL}_{n+1}(k) / B$: $\neg (c \sim_{s_i} c)$. -/
theorem not_isPanelAdj_glTitsSystem_self (n : ℕ) (i : Fin n)
    (c : Matrix.GeneralLinearGroup (Fin (n + 1)) k ⧸ (glTitsSystem k n).subgroupB) :
    ¬ PaperLib.TitsSystem.IsPanelAdj (glTitsSystem k n) (glTitsSystemSimple k n i) c c :=
  fun h ↦ h.ne rfl

/-- Off-apartment unipotent witness on $\mathrm{GL}_2(k) / B$: the lower unitriangular transvection
chamber $\bigl(\begin{smallmatrix} 1 & 0 \\ 1 & 1 \end{smallmatrix}\bigr) B$ lies outside
$\Sigma_0$. -/
theorem notMem_standardApartment_glTitsSystem_one_transvection :
    ((transvectionUnit (by decide : (1 : Fin 2) ≠ 0) (1 : k) :
        Matrix.GeneralLinearGroup (Fin 2) k) :
      Matrix.GeneralLinearGroup (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB) ∉
        PaperLib.TitsSystem.standardApartment (glTitsSystem k 1) := by
  rw [PaperLib.TitsSystem.mem_standardApartment_iff]
  rintro ⟨m, hm⟩
  let u : Matrix.GeneralLinearGroup (Fin 2) k :=
    transvectionUnit (by decide : (1 : Fin 2) ≠ 0) (1 : k)
  have hmem : (m : Matrix.GeneralLinearGroup (Fin 2) k)⁻¹ * u ∈ upperTriangularGroup (Fin 2) k := by
    simpa only [glTitsSystem_subgroupB] using QuotientGroup.eq.mp hm
  have hm_norm : (m : Matrix.GeneralLinearGroup (Fin 2) k) ∈
      Subgroup.normalizer (diagonalTorus k 2 : Set (Matrix.GeneralLinearGroup (Fin 2) k)) := by
    simpa only [glTitsSystem_subgroupN] using m.property
  obtain ⟨d, σ, hdσ⟩ := mem_normalizer_diagonalTorus_iff_exists.mp hm_norm
  have hperm : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
  rcases hperm σ with rfl | rfl
  · rw [map_one, mul_one] at hdσ
    have hu_mem : u ∈ upperTriangularGroup (Fin 2) k := by
      have hprod := (upperTriangularGroup (Fin 2) k).mul_mem
        (UpperTriangularGroup.diagonalTorus_le (mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩))
        (hdσ ▸ hmem)
      simpa only [mul_inv_cancel_left] using hprod
    have hentry := UpperTriangularGroup.mem_iff.mp hu_mem (i := 1) (j := 0) (by decide)
    rw [coe_transvectionUnit, Matrix.transvection] at hentry
    simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.single_apply_same, zero_add, one_ne_zero] at hentry
  · have hswap_u : (permutationGL (k := k) (Equiv.swap (0 : Fin 2) 1))⁻¹ * u ∈
        upperTriangularGroup (Fin 2) k := by
      have hm_eq : (m : Matrix.GeneralLinearGroup (Fin 2) k) =
          permutationGL (k := k) (Equiv.swap (0 : Fin 2) 1) *
            Matrix.GeneralLinearGroup.diagonal (fun i ↦ d ((Equiv.swap (0 : Fin 2) 1) i)) :=
        hdσ.trans (diagGL_mul_permutationGL (Equiv.swap (0 : Fin 2) 1) d)
      have hrew : (permutationGL (k := k) (Equiv.swap (0 : Fin 2) 1))⁻¹ * u =
          Matrix.GeneralLinearGroup.diagonal (fun i ↦ d ((Equiv.swap (0 : Fin 2) 1) i)) *
            ((m : Matrix.GeneralLinearGroup (Fin 2) k)⁻¹ * u) := by rw [hm_eq]; group
      exact hrew ▸ (upperTriangularGroup (Fin 2) k).mul_mem
        (UpperTriangularGroup.diagonalTorus_le (mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, rfl⟩))
        hmem
    have hentry := UpperTriangularGroup.mem_iff.mp hswap_u (i := 1) (j := 0) (by decide)
    rw [← map_inv, Equiv.swap_inv, Units.val_mul, permutationGL_coe, Equiv.swap_inv,
      coe_transvectionUnit, Matrix.transvection] at hentry
    simp [Equiv.Perm.permMatrix, Matrix.mul_apply] at hentry

end GLWitnesses

section RatWitnesses

private instance instNontrivialRatUnits : Nontrivial ℚˣ where
  exists_pair_ne := ⟨1, -1, by decide⟩

/-- Concrete `[Nontrivial]` witness for a Tits chamber space on $\mathrm{GL}_2(\mathbb{Q})$. -/
theorem nontrivial_quotient_glTitsSystem_rat_one :
    ∃ T : TitsSystem (Matrix.GeneralLinearGroup (Fin 2) ℚ),
      Nontrivial (Matrix.GeneralLinearGroup (Fin 2) ℚ ⧸ T.subgroupB) :=
  ⟨glTitsSystem ℚ 1, nontrivial_quotient_glTitsSystem ℚ 1⟩

/-- Combined concrete `[Nontrivial]` positive and negative witnesses on $\mathrm{GL}_2(\mathbb{Q})$:
nontriviality of the chamber space $G / B$, an $s$-adjacent pair, a non-$s$-adjacent pair, a
chamber inside `standardApartment`, and a unipotent chamber outside `standardApartment`. -/
theorem chamber_witnesses_glTitsSystem_rat_one :
    ∃ (T : TitsSystem (Matrix.GeneralLinearGroup (Fin 2) ℚ)) (s₀ : T.simple),
      Nontrivial (Matrix.GeneralLinearGroup (Fin 2) ℚ ⧸ T.subgroupB) ∧
        (∃ c d : Matrix.GeneralLinearGroup (Fin 2) ℚ ⧸ T.subgroupB,
          PaperLib.TitsSystem.IsPanelAdj T s₀ c d) ∧
        (∃ c d : Matrix.GeneralLinearGroup (Fin 2) ℚ ⧸ T.subgroupB,
          ¬ PaperLib.TitsSystem.IsPanelAdj T s₀ c d) ∧
        (∃ c : Matrix.GeneralLinearGroup (Fin 2) ℚ ⧸ T.subgroupB,
          c ∈ PaperLib.TitsSystem.standardApartment T) ∧
        (∃ c : Matrix.GeneralLinearGroup (Fin 2) ℚ ⧸ T.subgroupB,
          c ∉ PaperLib.TitsSystem.standardApartment T) := by
  let T := glTitsSystem ℚ 1
  let c₀ : Matrix.GeneralLinearGroup (Fin 2) ℚ ⧸ T.subgroupB :=
    ((1 : Matrix.GeneralLinearGroup (Fin 2) ℚ) : _ ⧸ T.subgroupB)
  exact ⟨T, glTitsSystemSimple ℚ 1 0, nontrivial_quotient_glTitsSystem ℚ 1,
    ⟨c₀, ((glTitsSystemSimpleRep ℚ 1 0 : Matrix.GeneralLinearGroup (Fin 2) ℚ) : _ ⧸ T.subgroupB),
      isPanelAdj_glTitsSystem_one_simpleRep ℚ 1 0⟩,
    ⟨c₀, c₀, not_isPanelAdj_glTitsSystem_self ℚ 1 0 c₀⟩,
    ⟨PaperLib.TitsSystem.apartmentEmbedding T 1,
      PaperLib.TitsSystem.apartmentEmbedding_mem_standardApartment T 1⟩,
    ⟨((transvectionUnit (by decide : (1 : Fin 2) ≠ 0) (1 : ℚ) :
        Matrix.GeneralLinearGroup (Fin 2) ℚ) : _ ⧸ T.subgroupB),
      notMem_standardApartment_glTitsSystem_one_transvection ℚ⟩⟩

end RatWitnesses

end PaperLib

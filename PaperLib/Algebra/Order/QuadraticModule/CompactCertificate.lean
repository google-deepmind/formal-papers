module

public import PaperLib.Algebra.Order.Positivstellensatz

/-!
# Compact-Certificate Putinar Positivstellensatz and Quadratic Module Representations

This module develops finite-generator sum-of-squares representations for
`AddSubmonoid.quadraticModuleClosure` and deduces the compact-certificate form of Putinar's
Positivstellensatz on `MvPolynomial σ ℝ` directly from Wörmann's theorem and
`MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule`.

## Main declarations

- `Subsemiring.preorderingClosure_singleton_toAddSubmonoid`,
  `AddSubmonoid.mem_quadraticModuleClosure_singleton_iff`,
  `AddSubmonoid.mem_quadraticModuleClosure_range_iff`: singleton collapse of preordering and
  quadratic-module closures, and finite-generator sum-of-squares membership characterizations.
- `AddSubmonoid.IsArchimedeanQuadraticModule.mono`,
  `AddSubmonoid.IsQuadraticModule.isArchimedeanQuadraticModule_of_mem_of_isCompact`,
  `MvPolynomial.isArchimedeanQuadraticModule_quadraticModuleClosure_of_compact_certificate`,
  `MvPolynomial.isCompact_basicClosedSet_of_compact_certificate`: upward monotonicity and
  Archimedeanity/compactness from a single compact-locus certificate `u ∈ M`.
- `MvPolynomial.mem_quadraticModuleClosure_of_compact_certificate`,
  `MvPolynomial.exists_sumSq_repr_of_compact_certificate`: compact-certificate Putinar
  Positivstellensatz and finite-generator SOS representation theorem.
- `MvPolynomial.unitSquare_compactCertificate_witness`,
  `MvPolynomial.hyperbolaSectorSet_compactCertificate_sharpness`: active unit-square certificate
  witness and Jacobi–Prestel sharpness contrast showing compactness of `basicClosedSet {u}` cannot
  be weakened to compactness of `basicClosedSet G`.

## References

* Soumya Kundu, Marian Anghel, *A Sum-of-Squares approach to the Stability and Control of
  Interconnected Systems using Vector Lyapunov Functions*, arXiv:1501.05266 (2015) (source
  licensed under CC-PDDC).
-/

@[expose] public section

namespace Subsemiring

section SingletonCollapse

variable {R : Type*} [CommSemiring R]

/-- For a singleton generator `{u}`, the preordering closure coincides as an additive submonoid
with the quadratic module closure `AddSubmonoid.quadraticModuleClosure {u}`. -/
theorem preorderingClosure_singleton_toAddSubmonoid (u : R) :
    (preorderingClosure {u}).toAddSubmonoid = AddSubmonoid.quadraticModuleClosure {u} := by
  refine le_antisymm ?_ ?_
  · let M₁ : AddSubmonoid R :=
      { carrier := {p | ∃ s₀ s₁ : R, IsSumSq s₀ ∧ IsSumSq s₁ ∧ p = s₀ + s₁ * u}
        zero_mem' := ⟨0, 0, .zero, .zero, by simp⟩
        add_mem' := fun {p q} ⟨a₀, a₁, ha₀, ha₁, hp⟩ ⟨b₀, b₁, hb₀, hb₁, hq⟩ ↦
          ⟨a₀ + b₀, a₁ + b₁, ha₀.add hb₀, ha₁.add hb₁, by rw [hp, hq]; ring⟩ }
    let S₁ : Subsemiring R :=
      { carrier := M₁
        zero_mem' := M₁.zero_mem
        add_mem' := M₁.add_mem
        one_mem' := ⟨1, 0, .one, .zero, by simp⟩
        mul_mem' := fun {p q} ⟨a₀, a₁, ha₀, ha₁, hp⟩ ⟨b₀, b₁, hb₀, hb₁, hq⟩ ↦
          ⟨a₀ * b₀ + a₁ * b₁ * u ^ 2, a₀ * b₁ + a₁ * b₀,
            (ha₀.mul hb₀).add ((ha₁.mul hb₁).mul (IsSquare.sq u).isSumSq),
            (ha₀.mul hb₁).add (ha₁.mul hb₀), by rw [hp, hq]; ring⟩ }
    have hS₁ : preorderingClosure {u} ≤ S₁ :=
      preorderingClosure_le_iff.mpr
        ⟨fun s hs ↦ ⟨s, 0, mem_sumSq.mp hs, .zero, by simp⟩,
          fun g hg ↦ ⟨0, 1, .zero, .one, by rw [Set.mem_singleton_iff.mp hg]; ring⟩⟩
    have hM₁_le : M₁ ≤ AddSubmonoid.quadraticModuleClosure {u} := by
      rintro _ ⟨s₀, s₁, hs₀, hs₁, rfl⟩
      have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure {u}
      have hu_mem := AddSubmonoid.subset_quadraticModuleClosure {u} (Set.mem_singleton u)
      have hs₁u : s₁ * u ∈ AddSubmonoid.quadraticModuleClosure {u} := by
        induction hs₁ with
        | zero => simp
        | @sq_add a b _ ih =>
          exact (show (a * a + b) * u = a ^ 2 * u + b * u by ring) ▸
            AddSubmonoid.add_mem _ (hqm.sq_mul_mem a hu_mem) ih
      exact AddSubmonoid.add_mem _ (hqm.mem_of_isSumSq hs₀) hs₁u
    exact fun _ hx ↦ hM₁_le (hS₁ hx)
  · exact (AddSubmonoid.quadraticModuleClosure_le_iff
      (isQuadraticModule_toAddSubmonoid_iff.mpr (sumSq_le_preorderingClosure {u}))).mpr
      (subset_preorderingClosure {u})

end SingletonCollapse

end Subsemiring

namespace AddSubmonoid

section FinRepr

variable {R : Type*} [CommSemiring R]

private lemma isSumSq_mul_mem_quadraticModuleClosure {G : Set R} {s g : R}
    (hs : IsSumSq s) (hg : g ∈ quadraticModuleClosure G) :
    s * g ∈ quadraticModuleClosure G := by
  have hqm := isQuadraticModule_quadraticModuleClosure G
  induction hs with
  | zero => simp
  | @sq_add a b _ ih =>
    exact (show (a * a + b) * g = a ^ 2 * g + b * g by ring) ▸
      add_mem (hqm.sq_mul_mem a hg) ih

/-- Membership characterization for a singleton-generated quadratic module over a commutative
semiring. -/
theorem mem_quadraticModuleClosure_singleton_iff (u p : R) :
    p ∈ quadraticModuleClosure {u} ↔
      ∃ s₀ s₁ : R, IsSumSq s₀ ∧ IsSumSq s₁ ∧ p = s₀ + s₁ * u := by
  refine ⟨fun hp ↦ ?_, fun ⟨s₀, s₁, hs₀, hs₁, hp⟩ ↦ ?_⟩
  · let M₁ : AddSubmonoid R :=
      { carrier := {q | ∃ s₀ s₁ : R, IsSumSq s₀ ∧ IsSumSq s₁ ∧ q = s₀ + s₁ * u}
        zero_mem' := ⟨0, 0, .zero, .zero, by simp⟩
        add_mem' := fun {a b} ⟨a₀, a₁, ha₀, ha₁, ha⟩ ⟨b₀, b₁, hb₀, hb₁, hb⟩ ↦
          ⟨a₀ + b₀, a₁ + b₁, ha₀.add hb₀, ha₁.add hb₁, by rw [ha, hb]; ring⟩ }
    have hM₁ : M₁.IsQuadraticModule := isQuadraticModule_iff.mpr
      ⟨⟨1, 0, .one, .zero, by simp⟩, fun a _ ⟨s₀, s₁, hs₀, hs₁, hq⟩ ↦
        ⟨a ^ 2 * s₀, a ^ 2 * s₁, (IsSquare.sq a).isSumSq.mul hs₀,
          (IsSquare.sq a).isSumSq.mul hs₁, by rw [hq]; ring⟩⟩
    exact (quadraticModuleClosure_le_iff hM₁).mpr
      (fun g hg ↦ ⟨0, 1, .zero, .one, by rw [Set.mem_singleton_iff.mp hg]; ring⟩) hp
  · rw [hp]
    exact add_mem ((isQuadraticModule_quadraticModuleClosure {u}).mem_of_isSumSq hs₀)
      (isSumSq_mul_mem_quadraticModuleClosure hs₁ (subset_quadraticModuleClosure {u} rfl))

/-- Membership characterization for a finitely indexed quadratic module over a commutative
semiring: `p ∈ quadraticModuleClosure (Set.range g)` iff `p = s₀ + ∑ j, s j * g j` for sums of
squares `s₀` and `s j`. -/
theorem mem_quadraticModuleClosure_range_iff {ι : Type*} [Fintype ι]
    (g : ι → R) (p : R) :
    p ∈ quadraticModuleClosure (Set.range g) ↔
      ∃ (s₀ : R) (s : ι → R), IsSumSq s₀ ∧ (∀ j, IsSumSq (s j)) ∧
        p = s₀ + ∑ j : ι, s j * g j := by
  classical
  refine ⟨fun hp ↦ ?_, fun ⟨s₀, s, hs₀, hs, hp⟩ ↦ ?_⟩
  · let M : AddSubmonoid R :=
      { carrier := {q | ∃ (s₀ : R) (s : ι → R),
          IsSumSq s₀ ∧ (∀ j, IsSumSq (s j)) ∧ q = s₀ + ∑ j : ι, s j * g j}
        zero_mem' := ⟨0, 0, .zero, fun _ ↦ .zero, by simp⟩
        add_mem' := fun {a b} ⟨a₀, sa, ha₀, hsa, ha⟩ ⟨b₀, sb, hb₀, hsb, hb⟩ ↦
          ⟨a₀ + b₀, fun j ↦ sa j + sb j, ha₀.add hb₀, fun j ↦ (hsa j).add (hsb j),
            by rw [ha, hb]; simp_rw [add_mul, Finset.sum_add_distrib]; ring⟩ }
    have hM : M.IsQuadraticModule := isQuadraticModule_iff.mpr
      ⟨⟨1, 0, .one, fun _ ↦ .zero, by simp⟩, fun a _ ⟨s₀, s, hs₀, hs, hq⟩ ↦
        ⟨a ^ 2 * s₀, fun j ↦ a ^ 2 * s j, (IsSquare.sq a).isSumSq.mul hs₀,
          fun j ↦ (IsSquare.sq a).isSumSq.mul (hs j), by
            rw [hq, mul_add, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring⟩⟩
    refine (quadraticModuleClosure_le_iff hM).mpr ?_ hp
    rintro _ ⟨j, rfl⟩
    refine ⟨0, fun k ↦ if k = j then 1 else 0, .zero, fun k ↦ by
      dsimp only; split_ifs <;> [exact .one; exact .zero], ?_⟩
    simp only [zero_add, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  · rw [hp]
    refine add_mem ((isQuadraticModule_quadraticModuleClosure _).mem_of_isSumSq hs₀) ?_
    exact sum_mem (S := quadraticModuleClosure (Set.range g)) fun j _ ↦
      isSumSq_mul_mem_quadraticModuleClosure (hs j)
        (subset_quadraticModuleClosure _ (Set.mem_range_self j))

end FinRepr

section ArchimedeanMono

variable {σ : Type*}

/-- Archimedeanity of quadratic modules on `MvPolynomial σ ℝ` is monotone upward under
inclusion. -/
theorem IsArchimedeanQuadraticModule.mono {M₁ M₂ : AddSubmonoid (MvPolynomial σ ℝ)}
    (h₁ : M₁.IsArchimedeanQuadraticModule) (h₂ : M₂.IsQuadraticModule) (hle : M₁ ≤ M₂) :
    M₂.IsArchimedeanQuadraticModule :=
  ⟨h₂, fun f ↦ let ⟨k, hk⟩ := h₁.2 f; ⟨k, hle hk⟩⟩

/-- **Compact-Certificate Archimedeanity**: if a quadratic module `M` on `MvPolynomial σ ℝ` in
finitely many variables (`[Finite σ]`) contains a polynomial `u` whose nonnegativity locus
`MvPolynomial.basicClosedSet {u}` is compact, then `M` is Archimedean. -/
theorem IsQuadraticModule.isArchimedeanQuadraticModule_of_mem_of_isCompact
    [Finite σ] {M : AddSubmonoid (MvPolynomial σ ℝ)} (hM : M.IsQuadraticModule)
    {u : MvPolynomial σ ℝ} (hu : u ∈ M)
    (hcomp : IsCompact (MvPolynomial.basicClosedSet {u})) :
    M.IsArchimedeanQuadraticModule := by
  have hpre :
      (Subsemiring.preorderingClosure {u}).toAddSubmonoid.IsArchimedeanQuadraticModule :=
    (MvPolynomial.isCompact_basicClosedSet_iff_isArchimedeanQuadraticModule_preorderingClosure
      (Set.finite_singleton u)).mp hcomp
  rw [Subsemiring.preorderingClosure_singleton_toAddSubmonoid u] at hpre
  exact hpre.mono hM ((quadraticModuleClosure_le_iff hM).mpr (Set.singleton_subset_iff.mpr hu))

end ArchimedeanMono

end AddSubmonoid

namespace MvPolynomial

section CompactCertificatePutinar

variable {σ : Type*} [Finite σ]

/-- If `u ∈ AddSubmonoid.quadraticModuleClosure G` has compact nonnegativity locus
`basicClosedSet {u}` (with `[Finite σ]`), then `AddSubmonoid.quadraticModuleClosure G` is
Archimedean. -/
theorem isArchimedeanQuadraticModule_quadraticModuleClosure_of_compact_certificate
    {G : Set (MvPolynomial σ ℝ)} {u : MvPolynomial σ ℝ}
    (hu : u ∈ AddSubmonoid.quadraticModuleClosure G)
    (hcomp : IsCompact (basicClosedSet {u})) :
    (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule :=
  (AddSubmonoid.isQuadraticModule_quadraticModuleClosure G)
    |>.isArchimedeanQuadraticModule_of_mem_of_isCompact hu hcomp

/-- If `u ∈ AddSubmonoid.quadraticModuleClosure G` has compact nonnegativity locus
`basicClosedSet {u}` (with `[Finite σ]`), then `basicClosedSet G` is compact. -/
theorem isCompact_basicClosedSet_of_compact_certificate
    {G : Set (MvPolynomial σ ℝ)} {u : MvPolynomial σ ℝ}
    (hu : u ∈ AddSubmonoid.quadraticModuleClosure G)
    (hcomp : IsCompact (basicClosedSet {u})) :
    IsCompact (basicClosedSet G) := by
  rw [← basicClosedSet_quadraticModuleClosure G]
  exact (isArchimedeanQuadraticModule_quadraticModuleClosure_of_compact_certificate hu hcomp)
    |>.isCompact_basicClosedSet

/-- **Compact-Certificate Putinar Positivstellensatz**: for `G ⊆ MvPolynomial σ ℝ` in finitely
many variables (`[Finite σ]`), if there exists `u ∈ AddSubmonoid.quadraticModuleClosure G` such
that `basicClosedSet {u}` is compact, then every polynomial `p` strictly positive on
`basicClosedSet G` belongs to `AddSubmonoid.quadraticModuleClosure G`. -/
theorem mem_quadraticModuleClosure_of_compact_certificate
    {G : Set (MvPolynomial σ ℝ)} {u : MvPolynomial σ ℝ}
    (hu : u ∈ AddSubmonoid.quadraticModuleClosure G)
    (hcomp : IsCompact (basicClosedSet {u}))
    {p : MvPolynomial σ ℝ} (hp : ∀ x ∈ basicClosedSet G, 0 < eval x p) :
    p ∈ AddSubmonoid.quadraticModuleClosure G :=
  mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule
    (isArchimedeanQuadraticModule_quadraticModuleClosure_of_compact_certificate hu hcomp)
    (basicClosedSet_quadraticModuleClosure G ▸ hp)

/-- **Finite-Generator Compact-Certificate Putinar Representation**: for a finitely indexed
family `g : ι → MvPolynomial σ ℝ` (`[Fintype ι]`, `[Finite σ]`), if there exists
`u ∈ AddSubmonoid.quadraticModuleClosure (Set.range g)` with compact `basicClosedSet {u}`, then
every polynomial `p` strictly positive on `basicClosedSet (Set.range g)` admits sums of squares
`s₀` and `s j` such that `p = s₀ + ∑ j, s j * g j`. -/
theorem exists_sumSq_repr_of_compact_certificate
    {ι : Type*} [Fintype ι] {g : ι → MvPolynomial σ ℝ} {u : MvPolynomial σ ℝ}
    (hu : u ∈ AddSubmonoid.quadraticModuleClosure (Set.range g))
    (hcomp : IsCompact (basicClosedSet {u}))
    {p : MvPolynomial σ ℝ} (hp : ∀ x ∈ basicClosedSet (Set.range g), 0 < eval x p) :
    ∃ (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ),
      IsSumSq s₀ ∧ (∀ j, IsSumSq (s j)) ∧ p = s₀ + ∑ j : ι, s j * g j :=
  (AddSubmonoid.mem_quadraticModuleClosure_range_iff g p).mp
    (mem_quadraticModuleClosure_of_compact_certificate hu hcomp hp)

end CompactCertificatePutinar

section Witnesses

/-- **Active compact-certificate witness**: on `MvPolynomial (Fin 2) ℝ`, the unit-square
generators `G = {1 - X 0 ^ 2, 1 - X 1 ^ 2}` admit the quadratic-module certificate
`u = (1 - X 0 ^ 2) + (1 - X 1 ^ 2)` whose nonnegativity locus is compact, certifying
`3 - X 0 - X 1 ∈ AddSubmonoid.quadraticModuleClosure G`. -/
theorem unitSquare_compactCertificate_witness :
    let G : Set (MvPolynomial (Fin 2) ℝ) := {1 - X 0 ^ 2, 1 - X 1 ^ 2}
    let u : MvPolynomial (Fin 2) ℝ := (1 - X 0 ^ 2) + (1 - X 1 ^ 2)
    u ∈ AddSubmonoid.quadraticModuleClosure G ∧
      IsCompact (basicClosedSet {u}) ∧
      (∀ x ∈ basicClosedSet G, 0 < eval x (3 - X 0 - X 1)) ∧
      (3 - X 0 - X 1 : MvPolynomial (Fin 2) ℝ) ∈ AddSubmonoid.quadraticModuleClosure G := by
  intro G u
  have hu : u ∈ AddSubmonoid.quadraticModuleClosure G :=
    AddSubmonoid.add_mem _
      (AddSubmonoid.subset_quadraticModuleClosure G (Set.mem_insert _ _))
      (AddSubmonoid.subset_quadraticModuleClosure G (Set.mem_insert_of_mem _ rfl))
  have hcomp : IsCompact (basicClosedSet {u}) := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin 2 ↦ isCompact_Icc (a := -2) (b := 2))
      (isClosed_basicClosedSet {u}) fun x hx i _ ↦ ?_
    have hev : 0 ≤ eval x u := hx u (Set.mem_singleton u)
    simp only [u, map_add, map_sub, map_one, map_pow, eval_X] at hev
    fin_cases i <;> exact ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩
  have hpos : ∀ x ∈ basicClosedSet G, 0 < eval x (3 - X 0 - X 1) := fun x hx ↦ by
    have h0 : 0 ≤ eval x (1 - X 0 ^ 2) := hx _ (Set.mem_insert _ _)
    have h1 : 0 ≤ eval x (1 - X 1 ^ 2) := hx _ (Set.mem_insert_of_mem _ rfl)
    simp only [map_sub, map_one, map_ofNat, map_pow, eval_X] at h0 h1 ⊢
    nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 1)]
  exact ⟨hu, hcomp, hpos, mem_quadraticModuleClosure_of_compact_certificate hu hcomp hpos⟩

/-- **Sharpness witness**: compactness of `basicClosedSet {u}` in
`mem_quadraticModuleClosure_of_compact_certificate` cannot be replaced by compactness of
`basicClosedSet G` alone. For `hyperbolaSectorSet`, `1 ∈ quadraticModuleClosure hyperbolaSectorSet`
has noncompact locus `basicClosedSet {1} = Set.univ`, `basicClosedSet hyperbolaSectorSet` is
compact, and `3 - X 0` is strictly positive on `basicClosedSet hyperbolaSectorSet` yet outside
`quadraticModuleClosure hyperbolaSectorSet`. -/
theorem hyperbolaSectorSet_compactCertificate_sharpness :
    (1 : MvPolynomial (Fin 2) ℝ) ∈ AddSubmonoid.quadraticModuleClosure hyperbolaSectorSet ∧
      ¬ IsCompact (basicClosedSet {(1 : MvPolynomial (Fin 2) ℝ)}) ∧
      IsCompact (basicClosedSet hyperbolaSectorSet) ∧
      (∀ x ∈ basicClosedSet hyperbolaSectorSet, 0 < eval x (3 - X 0)) ∧
      (3 - X 0 : MvPolynomial (Fin 2) ℝ) ∉
        AddSubmonoid.quadraticModuleClosure hyperbolaSectorSet := by
  have hnot_comp : ¬ IsCompact (basicClosedSet {(1 : MvPolynomial (Fin 2) ℝ)}) := by
    intro hc
    have heq : basicClosedSet {(1 : MvPolynomial (Fin 2) ℝ)} = Set.univ := by
      ext x; simp
    rw [heq] at hc
    obtain ⟨B, hB⟩ := (hc.image (continuous_apply (0 : Fin 2))).bddAbove
    have hmem : B + 1 ∈ (fun x : Fin 2 → ℝ ↦ x 0) '' Set.univ :=
      ⟨fun _ ↦ B + 1, Set.mem_univ _, rfl⟩
    linarith [hB hmem]
  obtain ⟨_, hcomp, _, hpos, hnot3, _⟩ :=
    isCompact_and_not_isArchimedeanQuadraticModule_hyperbolaSectorSet
  exact ⟨(AddSubmonoid.isQuadraticModule_quadraticModuleClosure _).one_mem,
    hnot_comp, hcomp, hpos, hnot3⟩

end Witnesses

end MvPolynomial

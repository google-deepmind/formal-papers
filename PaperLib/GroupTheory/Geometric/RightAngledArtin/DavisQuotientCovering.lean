module

public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisQuotient
public import Mathlib.Topology.Covering.Quotient
public import TauCeti.AlgebraicTopology.Cohomology.GroupCohomology
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Quotient `1`-Skeleton and Covering Map `|D_Γ| ⟶ |D_Γ / Λ|`

For a finite simple graph `Γ : SimpleGraph V` and a torsion-free normal subgroup `Λ ≤ W(Γ)`
avoiding short nontrivial elements, this module establishes the `1`-skeleton properties
(`no_isolated_corners_davisQuotientCubes`, `no_disconnecting_cubes_davisQuotientCubes`), the
covering map `|D_Γ| ⟶ |D_Γ / Λ|` (`isQuotientCoveringMap_davisQuotient`), the finite CW structure
on `|D_Γ / Λ|`, and the isomorphism `Hⁿ(|D_Γ / Λ|; M) ≅ Hⁿ(Λ, M)`.

## Main declarations

- **1-skeleton properties**: `SimpleGraph.davisQuotientOneSkeleton`,
  `SimpleGraph.no_isolated_corners_davisQuotientCubes`,
  `SimpleGraph.no_disconnecting_cubes_davisQuotientCubes`.
- **Covering space & cohomology**: `SimpleGraph.DavisComplexSpace`,
  `SimpleGraph.DavisQuotientSpace`, `SimpleGraph.davisQuotientRealizationMap`,
  `SimpleGraph.instFiniteCWTypeDavisQuotientSpace`,
  `SimpleGraph.isQuotientCoveringMap_davisQuotient`,
  `SimpleGraph.singularCohomologyQuotientIsoGroupCohomology`,
  `SimpleGraph.singularCohomology_quotient_ne_zero`.
-/

public section

noncomputable section

open CategoryTheory TauCeti

namespace SimpleGraph

/-! ### `1`-skeleton, no isolated corners, and no disconnecting cubes on `D_Γ / Λ` -/

section QuotientOneSkeleton

variable {V : Type*} (Γ : SimpleGraph V)

/-- The `1`-skeleton of the quotient complex `D_Γ / Λ`: two distinct quotient vertices are adjacent
iff `{q₁, q₂}` is a cube in `Γ.davisQuotientCubes Λ`. -/
@[expose] def davisQuotientOneSkeleton (Λ : Subgroup Γ.RightAngledCoxeterGroup) :
    SimpleGraph (Γ.DavisQuotientVertex Λ) := by
  classical
  exact
    { Adj := fun (q₁ q₂ : Γ.DavisQuotientVertex Λ) ↦
        q₁ ≠ q₂ ∧ {q₁, q₂} ∈ Γ.davisQuotientCubes Λ
      symm := ⟨fun q₁ q₂ ⟨hne, hmem⟩ ↦ ⟨hne.symm, Finset.pair_comm q₁ q₂ ▸ hmem⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }

/-- Adjacency characterization for `Γ.davisQuotientOneSkeleton Λ`. -/
@[simp]
theorem davisQuotientOneSkeleton_adj_iff (Λ : Subgroup Γ.RightAngledCoxeterGroup)
    [DecidableEq (Γ.DavisQuotientVertex Λ)] (q₁ q₂ : Γ.DavisQuotientVertex Λ) :
    (Γ.davisQuotientOneSkeleton Λ).Adj q₁ q₂ ↔
      q₁ ≠ q₂ ∧ {q₁, q₂} ∈ Γ.davisQuotientCubes Λ := by
  dsimp [davisQuotientOneSkeleton]
  congr! 2
  ext x; simp

private lemma adj_davisQuotientOneSkeleton_of_davisOneSkeleton
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} (htf : IsMulTorsionFree Λ)
    {u v : Γ.RightAngledCoxeterGroup} (huv : Γ.davisOneSkeleton.Adj u v) :
    (Γ.davisQuotientOneSkeleton Λ).Adj
      (Γ.davisQuotientProj Λ u) (Γ.davisQuotientProj Λ v) := by
  classical
  have huv_cube : {u, v} ∈ Γ.davisCubes :=
    (Γ.davisOneSkeleton_adj_iff_mem_davisCubes u v).mp huv |>.1
  have huv_ne : u ≠ v := Γ.davisOneSkeleton.ne_of_adj huv
  rw [davisQuotientOneSkeleton_adj_iff]
  refine ⟨fun heq ↦ huv_ne (Γ.injOn_davisQuotientProj_davisCube htf huv_cube
    (by simp) (by simp) heq), ⟨{u, v}, huv_cube, by simp⟩⟩

private def mapWalkQuotient {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (htf : IsMulTorsionFree Λ) {a b : Γ.RightAngledCoxeterGroup}
    (γ : Γ.davisOneSkeleton.Walk a b) :
    (Γ.davisQuotientOneSkeleton Λ).Walk
      (Γ.davisQuotientProj Λ a) (Γ.davisQuotientProj Λ b) :=
  γ.map
    { toFun := Γ.davisQuotientProj Λ
      map_rel' := fun {_ _} h ↦ Γ.adj_davisQuotientOneSkeleton_of_davisOneSkeleton htf h }

private lemma support_mapWalkQuotient {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (htf : IsMulTorsionFree Λ) {a b : Γ.RightAngledCoxeterGroup}
    (γ : Γ.davisOneSkeleton.Walk a b) :
    (Γ.mapWalkQuotient htf γ).support = γ.support.map (Γ.davisQuotientProj Λ) := by
  simp [mapWalkQuotient]

private lemma length_inv_mul_le_of_mem_davisCube [Finite V]
    {σ : Finset Γ.RightAngledCoxeterGroup} (hσ : σ ∈ Γ.davisCubes)
    {u v : Γ.RightAngledCoxeterGroup} (hu : u ∈ σ) (hv : v ∈ σ) :
    Γ.rightAngledCoxeterSystem.length (u⁻¹ * v) ≤ Nat.card V := by
  classical
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hS, hσeq⟩ := Γ.exists_davisCube_eq hσ hu
  rw [hσeq, Γ.mem_davisCube_iff] at hv
  obtain ⟨T, -, hT, hTeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS hv
  rw [hTeq, Γ.length_racgProd]
  calc T.card ≤ Fintype.card V := Finset.card_le_univ T
    _ = Nat.card V := (Nat.card_eq_fintype_card).symm

/-- **No isolated corners in `D_Γ / Λ`**: if `Γ` is not a complete graph and `Λ` is normal,
torsion-free, and avoids nontrivial elements of length `≤ Nat.card V + 1`, then every cube
`τ ∈ Γ.davisQuotientCubes Λ` and vertex `q ∈ τ` has a neighbor `q' ∉ τ` in the `1`-skeleton of
`D_Γ / Λ`. -/
theorem no_isolated_corners_davisQuotientCubes [Finite V] {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → Nat.card V + 1 < Γ.rightAngledCoxeterSystem.length g)
    (hnc : ¬ Γ.IsClique (Set.univ : Set V))
    {τ : Finset (Γ.DavisQuotientVertex Λ)} (hτ : τ ∈ Γ.davisQuotientCubes Λ)
    {q : Γ.DavisQuotientVertex Λ} (hq : q ∈ τ) :
    ∃ q' : Γ.DavisQuotientVertex Λ,
      (Γ.davisQuotientOneSkeleton Λ).Adj q q' ∧ q' ∉ τ := by
  classical
  obtain ⟨σ, hσ, rfl⟩ := hτ
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨S, hS, hσeq⟩ := Γ.exists_davisCube_eq hσ hv
  have ht : ∃ t : V, t ∉ S := by
    by_contra hall
    push Not at hall
    exact hnc (fun x _ y _ hxy ↦ hS (hall x) (hall y) hxy)
  obtain ⟨t, htS⟩ := ht
  have hadj : Γ.davisOneSkeleton.Adj v (v * Γ.racgSimple t) :=
    (Γ.davisOneSkeleton_adj_def v (v * Γ.racgSimple t)).mpr ⟨t, rfl⟩
  refine ⟨Γ.davisQuotientProj Λ (v * Γ.racgSimple t),
    Γ.adj_davisQuotientOneSkeleton_of_davisOneSkeleton htf hadj, ?_⟩
  intro hmem
  obtain ⟨u, hu, hqu⟩ := Finset.mem_image.mp hmem
  obtain ⟨g, hg, hgv⟩ := (Γ.davisQuotientProj_eq_iff Λ).mp hqu
  let h : Γ.RightAngledCoxeterGroup := v⁻¹ * g⁻¹ * v
  have hhΛ : h ∈ Λ := hnorm.conj_mem' _ (Subgroup.inv_mem _ hg) v
  have hlen_h : Γ.rightAngledCoxeterSystem.length h ≤ Nat.card V + 1 := by
    have heq : h = (v⁻¹ * u) * (Γ.racgSimple t)⁻¹ := by
      have hgu : g⁻¹ * v = u * (Γ.racgSimple t)⁻¹ := by
        calc g⁻¹ * v = g⁻¹ * (v * Γ.racgSimple t) * (Γ.racgSimple t)⁻¹ := by group
          _ = g⁻¹ * (g * u) * (Γ.racgSimple t)⁻¹ := by rw [← hgv]
          _ = u * (Γ.racgSimple t)⁻¹ := by group
      calc h = v⁻¹ * (g⁻¹ * v) := by simp only [h]; group
        _ = v⁻¹ * (u * (Γ.racgSimple t)⁻¹) := by rw [hgu]
        _ = (v⁻¹ * u) * (Γ.racgSimple t)⁻¹ := by group
    have hvu : Γ.rightAngledCoxeterSystem.length (v⁻¹ * u) ≤ Nat.card V :=
      Γ.length_inv_mul_le_of_mem_davisCube hσ hv hu
    have hst : Γ.rightAngledCoxeterSystem.length ((Γ.racgSimple t)⁻¹) = 1 := by
      rw [CoxeterSystem.length_inv, Γ.racgSimple_def, Γ.rightAngledCoxeterSystem.length_simple]
    rw [heq]
    exact (Γ.rightAngledCoxeterSystem.length_mul_le _ _).trans (by omega)
  have hh1 : h = 1 := by
    by_contra hne
    have := hr h hhΛ hne
    omega
  have hg1 : g = 1 := by
    have hginv : g⁻¹ = 1 := by
      calc g⁻¹ = v * h * v⁻¹ := by simp only [h]; group
        _ = 1 := by rw [hh1]; group
    exact inv_eq_one.mp hginv
  have hmem_σ : v * Γ.racgSimple t ∈ Γ.davisCube v S hS := by
    rw [← hσeq, ← hgv, hg1, one_mul]
    exact hu
  rw [Γ.mem_davisCube_iff, inv_mul_cancel_left] at hmem_σ
  obtain ⟨T, hTS, hT, hTeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS hmem_σ
  rw [← Γ.racgProd_singleton t] at hTeq
  have htT : {t} = T := Γ.racgProd_inj (by simp) hT hTeq
  exact htS (by simpa [← htT] using hTS)

private lemma mem_davisQuotientCube_image_iff {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    {σ : Finset Γ.RightAngledCoxeterGroup} {z : Γ.RightAngledCoxeterGroup} :
    (by classical exact Γ.davisQuotientProj Λ z ∈ σ.image (Γ.davisQuotientProj Λ)) ↔
      ∃ g ∈ Λ, g * z ∈ σ := by
  classical
  simp only [Finset.mem_image, Γ.davisQuotientProj_eq_iff]
  constructor
  · rintro ⟨x, hx, g, hg, hgx⟩
    exact ⟨g⁻¹, Subgroup.inv_mem _ hg, by rwa [← hgx, inv_mul_cancel_left]⟩
  · rintro ⟨g, hg, hgz⟩
    exact ⟨g * z, hgz, g⁻¹, Subgroup.inv_mem _ hg, by group⟩

/-- **No disconnecting cubes in `D_Γ / Λ`**: if every clique complement `Γ \ S` is connected and
`Λ` is normal, torsion-free, and avoids nontrivial elements of length `≤ 4 * Nat.card V + 4`, then
no cube `τ ∈ Γ.davisQuotientCubes Λ` disconnects `Γ.davisQuotientOneSkeleton Λ`. -/
theorem no_disconnecting_cubes_davisQuotientCubes [Finite V]
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 4 * Nat.card V + 4 < Γ.rightAngledCoxeterSystem.length g)
    (hconn : ∀ S : Finset V, Γ.IsClique (S : Set V) → (Γ.induce (S : Set V)ᶜ).Connected)
    {τ : Finset (Γ.DavisQuotientVertex Λ)} (hτ : τ ∈ Γ.davisQuotientCubes Λ)
    {q₁ q₂ : Γ.DavisQuotientVertex Λ} (hq₁ : q₁ ∉ τ) (hq₂ : q₂ ∉ τ) :
    ∃ γ : (Γ.davisQuotientOneSkeleton Λ).Walk q₁ q₂, ∀ z ∈ γ.support, z ∉ τ := by
  classical
  obtain ⟨σ, hσ, rfl⟩ := hτ
  obtain ⟨w₀, S, hS, hσeq⟩ := hσ
  have hσ_cube : σ = Γ.davisCube w₀ S hS := by
    ext x
    rw [← SetLike.mem_coe, hσeq]
    simp only [Set.mem_image, SetLike.mem_coe, Γ.mem_davisCube_iff hS]
    exact ⟨fun ⟨y, hy, hx⟩ ↦ by subst hx; simpa using hy,
      fun hx ↦ ⟨w₀⁻¹ * x, hx, mul_inv_cancel_left w₀ x⟩⟩
  subst hσ_cube
  obtain ⟨a, rfl⟩ := Γ.davisQuotientProj_surjective Λ q₁
  obtain ⟨b, rfl⟩ := Γ.davisQuotientProj_surjective Λ q₂
  obtain ⟨γ₀⟩ := Γ.connected_davisOneSkeleton a b
  have hsep : ∀ (g₁ g₂ : Γ.RightAngledCoxeterGroup) (u₁ u₂ : Γ.RightAngledCoxeterGroup),
      g₁ ∈ Λ → g₂ ∈ Λ → u₁ ∈ Γ.davisCube (g₁ * w₀) S hS →
      u₂ ∈ Γ.davisCube (g₂ * w₀) S hS → g₁ ≠ g₂ →
      2 * Nat.card V + 4 < Γ.rightAngledCoxeterSystem.length (u₁⁻¹ * u₂) := by
    intro g₁ g₂ u₁ u₂ hg₁ hg₂ hu₁ hu₂ hne
    let h : Γ.RightAngledCoxeterGroup := w₀⁻¹ * (g₁⁻¹ * g₂) * w₀
    have hhΛ : h ∈ Λ := hnorm.conj_mem' _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg₁) hg₂) w₀
    have hh1 : h ≠ 1 := fun h1 ↦ hne (by
      have : g₁⁻¹ * g₂ = 1 := by
        calc g₁⁻¹ * g₂ = w₀ * h * w₀⁻¹ := by simp only [h]; group
          _ = 1 := by rw [h1]; group
      exact inv_mul_eq_one.mp this)
    have hgt := hr h hhΛ hh1
    have ha1 := Γ.length_inv_mul_le_of_mem_davisCube (Γ.davisCube_mem_davisCubes (g₁ * w₀) S hS)
      (Γ.self_mem_davisCube (g₁ * w₀) S hS) hu₁
    have ha2 := Γ.length_inv_mul_le_of_mem_davisCube (Γ.davisCube_mem_davisCubes (g₂ * w₀) S hS)
      (Γ.self_mem_davisCube (g₂ * w₀) S hS) hu₂
    have heq : h = ((g₁ * w₀)⁻¹ * u₁) * (u₁⁻¹ * u₂) * ((g₂ * w₀)⁻¹ * u₂)⁻¹ := by
      simp only [h]; group
    rw [heq] at hgt
    have hle1 := Γ.rightAngledCoxeterSystem.length_mul_le
      (((g₁ * w₀)⁻¹ * u₁) * (u₁⁻¹ * u₂)) (((g₂ * w₀)⁻¹ * u₂)⁻¹)
    have hle2 := Γ.rightAngledCoxeterSystem.length_mul_le ((g₁ * w₀)⁻¹ * u₁) (u₁⁻¹ * u₂)
    have hinv : Γ.rightAngledCoxeterSystem.length (((g₂ * w₀)⁻¹ * u₂)⁻¹) =
        Γ.rightAngledCoxeterSystem.length ((g₂ * w₀)⁻¹ * u₂) :=
      Γ.rightAngledCoxeterSystem.length_inv _
    omega
  have hmem_trans : ∀ (g : Γ.RightAngledCoxeterGroup) (z : Γ.RightAngledCoxeterGroup),
      g * z ∈ Γ.davisCube w₀ S hS ↔ z ∈ Γ.davisCube (g⁻¹ * w₀) S hS := by
    intro g z
    simp only [Γ.mem_davisCube_iff]
    have : (g⁻¹ * w₀)⁻¹ * z = w₀⁻¹ * (g * z) := by group
    rw [this]
  suffices hgen : ∀ (n : ℕ) {x : Γ.RightAngledCoxeterGroup} (p : Γ.davisOneSkeleton.Walk x b),
      p.length ≤ n →
      Γ.davisQuotientProj Λ x ∉ (Γ.davisCube w₀ S hS).image (Γ.davisQuotientProj Λ) →
      ∃ γ : Γ.davisOneSkeleton.Walk x b,
        ∀ z ∈ γ.support,
          Γ.davisQuotientProj Λ z ∉ (Γ.davisCube w₀ S hS).image (Γ.davisQuotientProj Λ) by
    obtain ⟨γ, hγ⟩ := hgen γ₀.length γ₀ le_rfl hq₁
    refine ⟨Γ.mapWalkQuotient htf γ, fun z hz ↦ ?_⟩
    rw [Γ.support_mapWalkQuotient, List.mem_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact hγ u hu
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x p hpn hx
    cases p with
    | nil =>
      exact ⟨.nil, fun z hz ↦ by
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        subst hz; exact hx⟩
    | @cons _ y _ hxy p' =>
      by_cases hy :
          Γ.davisQuotientProj Λ y ∈ (Γ.davisCube w₀ S hS).image (Γ.davisQuotientProj Λ)
      · obtain ⟨g₀, hg₀, hgy⟩ := (Γ.mem_davisQuotientCube_image_iff).mp hy
        let g₁ : Γ.RightAngledCoxeterGroup := g₀⁻¹
        have hg₁ : g₁ ∈ Λ := Subgroup.inv_mem _ hg₀
        have hy₁ : y ∈ Γ.davisCube (g₁ * w₀) S hS := (hmem_trans g₀ y).mp hgy
        have hb₁ : b ∉ Γ.davisCube (g₁ * w₀) S hS := fun hb' ↦ hq₂ (by
          rw [Γ.mem_davisQuotientCube_image_iff]
          exact ⟨g₁⁻¹, Subgroup.inv_mem _ hg₁, by
            rw [hmem_trans, inv_inv]; exact hb'⟩)
        have hexit : ∀ (k : ℕ) {z : Γ.RightAngledCoxeterGroup}
            (q : Γ.davisOneSkeleton.Walk z b), q.length = k →
            z ∈ Γ.davisCube (g₁ * w₀) S hS → q.length < n →
            ∃ (v : Γ.RightAngledCoxeterGroup) (d : V)
              (q_suf : Γ.davisOneSkeleton.Walk (v * Γ.racgSimple d) b),
              v ∈ Γ.davisCube (g₁ * w₀) S hS ∧ d ∉ S ∧ q_suf.length < n := by
          intro k
          induction k with
          | zero =>
            intro z q hqk hz _
            cases q with
            | nil => exact absurd hz hb₁
            | cons _ _ => simp at hqk
          | succ k ihk =>
            intro z q hqk hz hqlen
            cases q with
            | nil => exact absurd hz hb₁
            | @cons _ z' _ hzz' q' =>
              have hq'k : q'.length = k := by
                simp only [SimpleGraph.Walk.length_cons] at hqk; omega
              by_cases hz' : z' ∈ Γ.davisCube (g₁ * w₀) S hS
              · exact ihk q' hq'k hz'
                  (by simp only [SimpleGraph.Walk.length_cons] at hqlen; omega)
              · obtain ⟨d, rfl⟩ := (Γ.davisOneSkeleton_adj_def z z').mp hzz'
                have hd : d ∉ S := fun hdS ↦ hz' (by
                  rw [Γ.mem_davisCube_iff]
                  have : (g₁ * w₀)⁻¹ * (z * Γ.racgSimple d) =
                      ((g₁ * w₀)⁻¹ * z) * Γ.racgSimple d := by group
                  rw [this, Γ.racgSimple_def]
                  exact Subgroup.mul_mem _ ((Γ.mem_davisCube_iff hS).mp hz)
                    (Γ.rightAngledCoxeterSystem.simple_mem_parabolic hdS))
                exact ⟨z, d, q', hz, hd, by
                  simp only [SimpleGraph.Walk.length_cons] at hqlen; omega⟩
        obtain ⟨v, d, q_suf, hv, hd, hq_len⟩ := hexit p'.length p' rfl hy₁
          (by simp only [SimpleGraph.Walk.length_cons] at hpn; omega)
        have hvd_not_img :
            Γ.davisQuotientProj Λ (v * Γ.racgSimple d) ∉
              (Γ.davisCube w₀ S hS).image (Γ.davisQuotientProj Λ) := by
          intro hmem
          obtain ⟨g₂, hg₂, hg₂_mem⟩ := (Γ.mem_davisQuotientCube_image_iff).mp hmem
          have hmem₂ : v * Γ.racgSimple d ∈ Γ.davisCube (g₂⁻¹ * w₀) S hS :=
            (hmem_trans g₂ _).mp hg₂_mem
          by_cases hgeq : g₁ = g₂⁻¹
          · rw [← hgeq] at hmem₂
            rw [Γ.mem_davisCube_iff] at hmem₂
            have hpar : Γ.racgSimple d ∈ Γ.rightAngledCoxeterSystem.parabolic (S : Set V) := by
              have : Γ.racgSimple d =
                  ((g₁ * w₀)⁻¹ * v)⁻¹ * ((g₁ * w₀)⁻¹ * (v * Γ.racgSimple d)) := by group
              rw [this]
              exact Subgroup.mul_mem _ (Subgroup.inv_mem _ ((Γ.mem_davisCube_iff hS).mp hv)) hmem₂
            obtain ⟨T, hTS, hT, hTeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS hpar
            rw [← Γ.racgProd_singleton d] at hTeq
            have hdT : {d} = T := Γ.racgProd_inj (by simp) hT hTeq
            exact hd (by simpa [← hdT] using hTS)
          · have hsep' := hsep g₁ g₂⁻¹ v (v * Γ.racgSimple d) hg₁ (Subgroup.inv_mem _ hg₂)
              hv hmem₂ hgeq
            have hlen1 :
                Γ.rightAngledCoxeterSystem.length (v⁻¹ * (v * Γ.racgSimple d)) = 1 := by
              rw [inv_mul_cancel_left, Γ.racgSimple_def, Γ.rightAngledCoxeterSystem.length_simple]
            omega
        obtain ⟨γ_suf, hγ_suf⟩ := ih q_suf.length hq_len q_suf le_rfl hvd_not_img
        obtain ⟨c, rfl⟩ := (Γ.davisOneSkeleton_adj_def y x).mp hxy.symm
        have hc : c ∉ S := fun hcS ↦ hx (by
          rw [Γ.mem_davisQuotientCube_image_iff]
          refine ⟨g₁⁻¹, Subgroup.inv_mem _ hg₁, ?_⟩
          rw [hmem_trans, inv_inv, Γ.mem_davisCube_iff]
          have : (g₁ * w₀)⁻¹ * (y * Γ.racgSimple c) =
              ((g₁ * w₀)⁻¹ * y) * Γ.racgSimple c := by group
          rw [this, Γ.racgSimple_def]
          exact Subgroup.mul_mem _ ((Γ.mem_davisCube_iff hS).mp hy₁)
            (Γ.rightAngledCoxeterSystem.simple_mem_parabolic hcS))
        obtain ⟨q_mid, hq_mid⟩ := Γ.exists_walk_avoiding_cube_dist_le_two hconn hS hy₁ hv hc hd
        refine ⟨q_mid.append γ_suf, fun z hz ↦ ?_⟩
        rcases (SimpleGraph.Walk.mem_support_append_iff q_mid γ_suf).mp hz with h | h
        · obtain ⟨hz₁, hzlen⟩ := hq_mid z h
          intro hmem
          obtain ⟨g₂, hg₂, hg₂_mem⟩ := (Γ.mem_davisQuotientCube_image_iff).mp hmem
          have hmem₂ : z ∈ Γ.davisCube (g₂⁻¹ * w₀) S hS := (hmem_trans g₂ _).mp hg₂_mem
          by_cases hgeq : g₁ = g₂⁻¹
          · exact hz₁ (hgeq ▸ hmem₂)
          · have hsep' := hsep g₁ g₂⁻¹ (g₁ * w₀) z hg₁ (Subgroup.inv_mem _ hg₂)
              (Γ.self_mem_davisCube (g₁ * w₀) S hS) hmem₂ hgeq
            have hS_le : S.card ≤ Nat.card V := by
              let : Fintype V := Fintype.ofFinite V
              exact (Finset.card_le_univ S).trans_eq Nat.card_eq_fintype_card.symm
            omega
        · exact hγ_suf z h
      · obtain ⟨γ', hγ'⟩ := ih p'.length
          (by simp only [SimpleGraph.Walk.length_cons] at hpn; omega) p' le_rfl hy
        refine ⟨.cons hxy γ', fun z hz ↦ ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | h
        · exact hx
        · exact hγ' z h

end QuotientOneSkeleton

/-! ### Covering space `|D_Γ| ⟶ |D_Γ / Λ|` and singular vs group cohomology -/

section QuotientCovering

variable {V : Type*} (Γ : SimpleGraph V)

/-- The simplicial realization `|D_Γ|` of the order complex of Davis cubes. -/
abbrev DavisComplexSpace :=
  AbstractSimplicialComplex.Realization
    (AbstractSimplicialComplex.orderComplex
      {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes})

/-- The simplicial realization `|D_Γ / Λ|` of the order complex of quotient cubes. -/
abbrev DavisQuotientSpace (Λ : Subgroup Γ.RightAngledCoxeterGroup) :=
  AbstractSimplicialComplex.Realization
    (AbstractSimplicialComplex.orderComplex
      {τ : Finset (Γ.DavisQuotientVertex Λ) // τ ∈ Γ.davisQuotientCubes Λ})

private def davisCubeMulOrderIso (g : Γ.RightAngledCoxeterGroup) :
    {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes} ≃o
      {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes} := by
  classical
  have hmem : ∀ (k : Γ.RightAngledCoxeterGroup) {σ : Finset Γ.RightAngledCoxeterGroup},
      σ ∈ Γ.davisCubes → σ.image (k * ·) ∈ Γ.davisCubes := by
    rintro k σ ⟨w, S, hS, hσ⟩
    refine ⟨k * w, S, hS, ?_⟩
    ext x
    simp only [Finset.coe_image, Set.mem_image, hσ]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, by group⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨w * p, ⟨p, hp, rfl⟩, by group⟩
  exact
    { toFun := fun σ ↦ ⟨σ.val.image (g * ·), hmem g σ.property⟩
      invFun := fun σ ↦ ⟨σ.val.image (g⁻¹ * ·), hmem g⁻¹ σ.property⟩
      left_inv := fun σ ↦ Subtype.ext (by ext x; simp)
      right_inv := fun σ ↦ Subtype.ext (by ext x; simp)
      map_rel_iff' := fun {σ₁ σ₂} ↦ by
        change σ₁.val.image (g * ·) ⊆ σ₂.val.image (g * ·) ↔ σ₁.val ⊆ σ₂.val
        exact ⟨fun h x hx ↦ by
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hx))
          exact (mul_left_cancel hyx) ▸ hy, Finset.image_subset_image⟩ }

/-- Left-translation homeomorphism on `|D_Γ|` induced by `g : W(Γ)`. -/
def davisComplexTranslate (g : Γ.RightAngledCoxeterGroup) :
    C(Γ.DavisComplexSpace, Γ.DavisComplexSpace) := by
  classical
  exact (AbstractSimplicialComplex.orderComplexMap
    ⟨Γ.davisCubeMulOrderIso g, (Γ.davisCubeMulOrderIso g).monotone⟩).realizationMap

private lemma davisComplexTranslate_val (g : Γ.RightAngledCoxeterGroup)
    (x : Γ.DavisComplexSpace)
    (σ : {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes}) :
    (Γ.davisComplexTranslate g x).val σ = x.val ((Γ.davisCubeMulOrderIso g).symm σ) := by
  classical
  let f : {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes} →o
      {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes} :=
    ⟨Γ.davisCubeMulOrderIso g, (Γ.davisCubeMulOrderIso g).monotone⟩
  rw [davisComplexTranslate, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  have hinj : Function.Injective (AbstractSimplicialComplex.orderComplexMap f) := by
    rw [AbstractSimplicialComplex.coe_orderComplexMap]
    exact (Γ.davisCubeMulOrderIso g).injective
  have hsymm : (AbstractSimplicialComplex.orderComplexMap f)
      ((Γ.davisCubeMulOrderIso g).symm σ) = σ := by
    rw [AbstractSimplicialComplex.orderComplexMap_apply]
    exact (Γ.davisCubeMulOrderIso g).apply_symm_apply σ
  calc (Finsupp.mapDomain (AbstractSimplicialComplex.orderComplexMap f) x.val) σ
      = (Finsupp.mapDomain (AbstractSimplicialComplex.orderComplexMap f) x.val)
          ((AbstractSimplicialComplex.orderComplexMap f)
            ((Γ.davisCubeMulOrderIso g).symm σ)) := by rw [hsymm]
    _ = x.val ((Γ.davisCubeMulOrderIso g).symm σ) :=
        Finsupp.mapDomain_apply_of_injective hinj x.val ((Γ.davisCubeMulOrderIso g).symm σ)

/-- Left-multiplication action of a subgroup `Λ ≤ W(Γ)` on the Davis complex realization `|D_Γ|`.
-/
scoped instance instMulActionDavisComplexSpace (Λ : Subgroup Γ.RightAngledCoxeterGroup) :
    MulAction Λ Γ.DavisComplexSpace where
  smul g x := Γ.davisComplexTranslate g.val x
  one_smul x := by
    apply Subtype.ext; ext σ
    change (Γ.davisComplexTranslate 1 x).val σ = x.val σ
    rw [davisComplexTranslate_val]
    congr 1
    apply Subtype.ext; ext w; simp [davisCubeMulOrderIso]
  mul_smul g h x := by
    apply Subtype.ext; ext σ
    change (Γ.davisComplexTranslate (g.val * h.val) x).val σ =
      (Γ.davisComplexTranslate g.val (Γ.davisComplexTranslate h.val x)).val σ
    rw [davisComplexTranslate_val, davisComplexTranslate_val, davisComplexTranslate_val]
    congr 1
    apply Subtype.ext; ext w; simp [davisCubeMulOrderIso, inv_mul_eq_iff_eq_mul, mul_assoc]

/-- Continuity of the action of `Λ` on `|D_Γ|`. -/
scoped instance instContinuousConstSMulDavisComplexSpace
    (Λ : Subgroup Γ.RightAngledCoxeterGroup) :
    ContinuousConstSMul Λ Γ.DavisComplexSpace where
  continuous_const_smul g := by
    change Continuous fun x ↦ Γ.davisComplexTranslate g.val x
    exact (Γ.davisComplexTranslate g.val).continuous

private def davisQuotientOrderHom (Λ : Subgroup Γ.RightAngledCoxeterGroup) :
    {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes} →o
      {τ : Finset (Γ.DavisQuotientVertex Λ) // τ ∈ Γ.davisQuotientCubes Λ} := by
  classical
  exact
    { toFun := fun σ ↦ ⟨σ.val.image (Γ.davisQuotientProj Λ), ⟨σ.val, σ.property, rfl⟩⟩
      monotone' := fun _ _ h ↦ Finset.image_subset_image h }

private def davisQuotientSimplicialMap (Λ : Subgroup Γ.RightAngledCoxeterGroup) := by
  classical
  exact AbstractSimplicialComplex.orderComplexMap (Γ.davisQuotientOrderHom Λ)

/-- Simplicial projection from `|D_Γ|` to `|D_Γ / Λ|`. -/
def davisQuotientRealizationMap (Λ : Subgroup Γ.RightAngledCoxeterGroup) :
    C(Γ.DavisComplexSpace, Γ.DavisQuotientSpace Λ) := by
  classical
  exact (Γ.davisQuotientSimplicialMap Λ).realizationMap

/-- When `Λ` has finite index, `|D_Γ / Λ|` is a compact Hausdorff finite CW complex. -/
instance instFiniteCWTypeDavisQuotientSpace (Λ : Subgroup Γ.RightAngledCoxeterGroup)
    [Λ.FiniteIndex] : TauCeti.FiniteCWType (Γ.DavisQuotientSpace Λ) := by
  have hfin_vert := (Γ.finite_davisQuotientCubes Λ).to_subtype
  have : Finite (SetLike.Face
      (AbstractSimplicialComplex.orderComplex
        {τ : Finset (Γ.DavisQuotientVertex Λ) // τ ∈ Γ.davisQuotientCubes Λ})) :=
    Subtype.finite
  exact AbstractSimplicialComplex.instFiniteCWTypeRealization _

private lemma exists_standardSimplex_map_eq {α β : Type*} [DecidableEq β]
    {f : α → β} {s : Finset α} {c : Finset β} (hf : Set.InjOn f (s : Set α))
    (himg : s.image f = c)
    (y : AbstractSimplicialComplex.StandardSimplex c) :
    ∃ x : AbstractSimplicialComplex.StandardSimplex s,
      (AbstractSimplicialComplex.StandardSimplex.map x f).val = y.val := by
  classical
  let x₀ : α →₀ ℝ := Finsupp.onFinset s (fun a ↦ if a ∈ s then y.val (f a) else 0) (fun a ha ↦ by
    by_contra hna; simp [hna] at ha)
  have hx₀_apply : ∀ a, x₀ a = if a ∈ s then y.val (f a) else 0 := fun a ↦ rfl
  have hx₀_supp : x₀.support ⊆ s := Finsupp.support_onFinset_subset
  have hx₀_mem : x₀ ∈ convexHull ℝ
      ((s.image (fun a ↦ Finsupp.single a (1 : ℝ)) : Finset (α →₀ ℝ)) : Set (α →₀ ℝ)) := by
    rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
    refine ⟨fun a ↦ ?_, ?_, hx₀_supp⟩
    · rw [hx₀_apply]
      split_ifs
      · exact AbstractSimplicialComplex.StandardSimplex.nonneg y (f a)
      · exact le_rfl
    · rw [Finsupp.sum_of_support_subset x₀ hx₀_supp _ (fun _ _ ↦ rfl)]
      calc ∑ a ∈ s, x₀ a
          = ∑ a ∈ s, y.val (f a) := Finset.sum_congr rfl fun a ha ↦ by simp [hx₀_apply, ha]
        _ = ∑ b ∈ s.image f, y.val b := (Finset.sum_image (fun a ha b hb hab ↦ hf ha hb hab)).symm
        _ = y.val.sum (fun _ r ↦ r) := by
            rw [himg, Finsupp.sum_of_support_subset y.val
              (AbstractSimplicialComplex.StandardSimplex.support_subset y) _ (fun _ _ ↦ rfl)]
        _ = 1 := AbstractSimplicialComplex.StandardSimplex.sum_eq_one y
  refine ⟨⟨x₀, by convert hx₀_mem⟩, ?_⟩
  rw [AbstractSimplicialComplex.StandardSimplex.map_val]
  ext b
  rw [Finsupp.mapDomain_apply, Finsupp.sum_of_support_subset x₀ hx₀_supp _ (fun _ _ ↦ by simp)]
  calc ∑ a ∈ s, Finsupp.single (f a) (x₀ a) b
      = ∑ a ∈ s, (if f a = b then y.val (f a) else 0) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          simp only [hx₀_apply a, ha, ↓reduceIte, Finsupp.single_apply, eq_comm]
    _ = ∑ a ∈ s, (if f a = b then y.val b else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          split_ifs with h <;> simp [h]
    _ = if b ∈ s.image f then y.val b else 0 := by
          by_cases hb : b ∈ s.image f
          · obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp hb
            simp only [Finset.mem_image_of_mem _ ha₀, ↓reduceIte]
            rw [Finset.sum_eq_single a₀]
            · simp
            · intro a ha ha0
              have hne : f a ≠ f a₀ := fun h ↦ ha0 (hf ha ha₀ h)
              simp [hne]
            · intro h; exact absurd ha₀ h
          · simp only [hb, ↓reduceIte]
            exact Finset.sum_eq_zero fun a ha ↦ by
              have hne : f a ≠ b := fun h ↦ hb (h ▸ Finset.mem_image_of_mem _ ha)
              simp [hne]
    _ = y.val b := by
          split_ifs with hb
          · rfl
          · exact (Finsupp.notMem_support_iff.mp fun h ↦
              hb (himg ▸ AbstractSimplicialComplex.StandardSimplex.support_subset y h)).symm

/-- **Covering map onto the quotient `|D_Γ / Λ|`**: if `Λ` is normal, torsion-free, and avoids
nontrivial elements of length `≤ 2 * Nat.card V`, then `Γ.davisQuotientRealizationMap Λ` is a
quotient covering map for the action of `Λ` on `|D_Γ|`. -/
theorem isQuotientCoveringMap_davisQuotient [Finite V] {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g) :
    IsQuotientCoveringMap (Γ.davisQuotientRealizationMap Λ) Λ := by
  classical
  let K := AbstractSimplicialComplex.orderComplex
    {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes}
  let Q := AbstractSimplicialComplex.orderComplex
    {τ : Finset (Γ.DavisQuotientVertex Λ) // τ ∈ Γ.davisQuotientCubes Λ}
  let sf := Γ.davisQuotientSimplicialMap Λ
  have hsf_val : ∀ σ, (sf σ).val = σ.val.image (Γ.davisQuotientProj Λ) := fun σ ↦ by
    dsimp [sf, davisQuotientSimplicialMap]
    rw [AbstractSimplicialComplex.orderComplexMap_apply]
    change (by classical exact σ.val.image (Γ.davisQuotientProj Λ)) =
      σ.val.image (Γ.davisQuotientProj Λ)
    ext q; simp
  have hsub_of_image_sub : ∀ {σ₁ σ₂ σmax : Finset Γ.RightAngledCoxeterGroup},
      σmax ∈ Γ.davisCubes → σ₁ ⊆ σmax → σ₂ ⊆ σmax →
      σ₁.image (Γ.davisQuotientProj Λ) ⊆ σ₂.image (Γ.davisQuotientProj Λ) → σ₁ ⊆ σ₂ := by
    intro σ₁ σ₂ σmax hσmax h1 h2 hsub x hx₁
    obtain ⟨y, hy₂, hxy⟩ := Finset.mem_image.mp (hsub (Finset.mem_image_of_mem _ hx₁))
    have heq := Γ.injOn_davisQuotientProj_davisCube htf hσmax (h1 hx₁) (h2 hy₂) hxy.symm
    exact heq ▸ hy₂
  have hlift_face : ∀ c : SetLike.Face Q,
      ∃ s : SetLike.Face K, s.val.image sf = c.val ∧
        Set.InjOn sf (s.val : Set _) := by
    intro c
    have hc := (AbstractSimplicialComplex.mem_orderComplex_iff).mp c.property
    obtain ⟨τmax, hτmax, hmax⟩ := c.val.exists_max_image (fun τ ↦ τ.val.card) hc.1
    have hτmax_le : ∀ τ ∈ c.val, τ ≤ τmax := fun τ hτ ↦
      (hc.2.total hτ hτmax).elim id fun hle ↦
        le_of_eq (Subtype.ext (Finset.eq_of_subset_of_card_le hle (hmax τ hτ))).symm
    obtain ⟨σmax, hσmax, hτmax_eq⟩ := τmax.property
    have h_lift_elem : ∀ τ ∈ c.val,
        ∃ σ ∈ Γ.davisCubes, σ ⊆ σmax ∧ σ.image (Γ.davisQuotientProj Λ) = τ.val := by
      intro τ hτ
      obtain ⟨σ₀, hσ₀, hτ_eq⟩ := τ.property
      have hsub : σ₀.image (Γ.davisQuotientProj Λ) ⊆ σmax.image (Γ.davisQuotientProj Λ) := by
        have h1 : σ₀.image (Γ.davisQuotientProj Λ) = τ.val := by rw [hτ_eq]
        have h2 : σmax.image (Γ.davisQuotientProj Λ) = τmax.val := by rw [hτmax_eq]
        rw [h1, h2]
        exact hτmax_le τ hτ
      obtain ⟨g, hg, hgsub⟩ := Γ.exists_smul_subset_of_image_subset hnorm hr hσ₀ hσmax hsub
      refine ⟨σ₀.image (g * ·), (Γ.davisCubeMulOrderIso g ⟨σ₀, hσ₀⟩).property, hgsub, ?_⟩
      rw [hτ_eq]
      ext q
      simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hq⟩ ↦ ⟨x, hx, by rw [← hq, Γ.davisQuotientProj_mul_mem Λ hg]⟩,
        fun ⟨x, hx, hq⟩ ↦ ⟨g * x, ⟨x, hx, rfl⟩, by rw [Γ.davisQuotientProj_mul_mem Λ hg, hq]⟩⟩
    choose lift_σ hlift_mem hlift_sub hlift_img using fun τ : {τ // τ ∈ c.val} ↦
      h_lift_elem τ.val τ.property
    let sfin : Finset {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes} :=
      c.val.attach.image fun τ ↦ ⟨lift_σ τ, hlift_mem τ⟩
    have hsf_lift : ∀ τ : {τ // τ ∈ c.val}, sf ⟨lift_σ τ, hlift_mem τ⟩ = τ.val := fun τ ↦
      Subtype.ext ((hsf_val _).trans (hlift_img τ))
    have hsfin_mem : sfin ∈ K := by
      rw [AbstractSimplicialComplex.mem_orderComplex_iff]
      refine ⟨hc.1.attach.image _, fun a ha b hb _ ↦ ?_⟩
      simp only [sfin, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and] at ha hb
      rcases ha with ⟨τ₁, rfl⟩
      rcases hb with ⟨τ₂, rfl⟩
      rcases hc.2.total τ₁.property τ₂.property with h12 | h21
      · refine Or.inl (hsub_of_image_sub hσmax (hlift_sub τ₁) (hlift_sub τ₂) ?_)
        rw [hlift_img τ₁, hlift_img τ₂]
        exact h12
      · refine Or.inr (hsub_of_image_sub hσmax (hlift_sub τ₂) (hlift_sub τ₁) ?_)
        rw [hlift_img τ₂, hlift_img τ₁]
        exact h21
    refine ⟨⟨sfin, hsfin_mem⟩, ?_, ?_⟩
    · ext τ
      simp only [sfin, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨σ, ⟨τ₀, rfl⟩, rfl⟩
        rw [hsf_lift τ₀]
        exact τ₀.property
      · intro hτ
        exact ⟨⟨lift_σ ⟨τ, hτ⟩, hlift_mem ⟨τ, hτ⟩⟩, ⟨⟨τ, hτ⟩, rfl⟩, hsf_lift ⟨τ, hτ⟩⟩
    · intro a ha b hb hab
      simp only [sfin, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and] at ha hb
      rcases ha with ⟨τ₁, rfl⟩
      rcases hb with ⟨τ₂, rfl⟩
      have hτeq : τ₁ = τ₂ := Subtype.ext (by
        rw [← hsf_lift τ₁, ← hsf_lift τ₂]
        exact hab)
      subst hτeq
      rfl
  have hsurj : Function.Surjective (Γ.davisQuotientRealizationMap Λ) := by
    intro y
    obtain ⟨s, hs_img, hs_inj⟩ := hlift_face (Q.carrier y)
    obtain ⟨x_std, hx_std⟩ := exists_standardSimplex_map_eq hs_inj hs_img
      ⟨y.val, AbstractSimplicialComplex.mem_convexHull_carrier Q y⟩
    refine ⟨AbstractSimplicialComplex.faceInclusion K s x_std, ?_⟩
    apply Subtype.ext
    rw [davisQuotientRealizationMap, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
    have hmap : Finsupp.mapDomain sf (AbstractSimplicialComplex.faceInclusion K s x_std : _ →₀ ℝ) =
        (AbstractSimplicialComplex.StandardSimplex.map x_std sf).val := by
      rw [AbstractSimplicialComplex.faceInclusion_val,
        AbstractSimplicialComplex.StandardSimplex.map_val]
    exact hmap.trans hx_std
  have hquot : Topology.IsQuotientMap (Γ.davisQuotientRealizationMap Λ) := by
    rw [Topology.isQuotientMap_iff_isClosed]
    refine ⟨hsurj, fun s ↦ ⟨fun hs ↦ hs.preimage (Γ.davisQuotientRealizationMap Λ).continuous,
      fun hpre ↦ ?_⟩⟩
    rw [AbstractSimplicialComplex.isClosed_iff_faceInclusion]
    intro c
    obtain ⟨σ, hσ_img, hσ_inj⟩ := hlift_face c
    let toFun : AbstractSimplicialComplex.StandardSimplex σ.val →
        AbstractSimplicialComplex.StandardSimplex c.val := fun x ↦
      ⟨(AbstractSimplicialComplex.StandardSimplex.map x sf).val,
        hσ_img ▸ (AbstractSimplicialComplex.StandardSimplex.map x sf).property⟩
    have hcont_val : Continuous
        (fun y : AbstractSimplicialComplex.StandardSimplex (σ.val.image sf) ↦ (y.val : _ → ℝ)) :=
      continuous_induced_dom
    have hcont : Continuous toFun := continuous_induced_rng.mpr
      (hcont_val.comp (AbstractSimplicialComplex.StandardSimplex.continuous_map sf))
    have hinj : Function.Injective toFun := by
      intro x₁ x₂ h
      apply Subtype.ext
      ext a
      have hv : Finsupp.mapDomain sf x₁.val = Finsupp.mapDomain sf x₂.val := by
        simpa [toFun, AbstractSimplicialComplex.StandardSimplex.map_val] using
          congrArg Subtype.val h
      by_cases ha : a ∈ σ.val
      · have h1 := Finsupp.mapDomain_apply' (σ.val : Set _) x₁.val
          (AbstractSimplicialComplex.StandardSimplex.support_subset x₁) hσ_inj ha
        have h2 := Finsupp.mapDomain_apply' (σ.val : Set _) x₂.val
          (AbstractSimplicialComplex.StandardSimplex.support_subset x₂) hσ_inj ha
        rw [← h1, ← h2, hv]
      · have h1 : a ∉ x₁.val.support := fun hs ↦
          ha (AbstractSimplicialComplex.StandardSimplex.support_subset x₁ hs)
        have h2 : a ∉ x₂.val.support := fun hs ↦
          ha (AbstractSimplicialComplex.StandardSimplex.support_subset x₂ hs)
        rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
    have hsurj_simp : Function.Surjective toFun := fun y ↦ by
      obtain ⟨x, hx⟩ := exists_standardSimplex_map_eq hσ_inj hσ_img y
      exact ⟨x, Subtype.ext hx⟩
    let e_simp : AbstractSimplicialComplex.StandardSimplex σ.val ≃ₜ
        AbstractSimplicialComplex.StandardSimplex c.val :=
      hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFun ⟨hinj, hsurj_simp⟩)
    have hcomp : (AbstractSimplicialComplex.faceInclusion Q c) ∘ e_simp =
        (Γ.davisQuotientRealizationMap Λ) ∘ (AbstractSimplicialComplex.faceInclusion K σ) := by
      ext x v
      simp only [Function.comp_apply, AbstractSimplicialComplex.faceInclusion_val,
        davisQuotientRealizationMap, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
      change (toFun x).val v = (Finsupp.mapDomain (Γ.davisQuotientSimplicialMap Λ) x.val) v
      rw [AbstractSimplicialComplex.StandardSimplex.map_val]
    have hclosed_pre : IsClosed ((AbstractSimplicialComplex.faceInclusion K σ) ⁻¹'
        ((Γ.davisQuotientRealizationMap Λ) ⁻¹' s)) :=
      hpre.preimage (AbstractSimplicialComplex.continuous_faceInclusion K σ)
    rw [← Set.preimage_comp, ← hcomp, Set.preimage_comp] at hclosed_pre
    exact e_simp.isClosed_preimage.mp hclosed_pre
  have hsf_mul : ∀ (g : Γ.RightAngledCoxeterGroup) (hg : g ∈ Λ) (σ),
      sf (Γ.davisCubeMulOrderIso g σ) = sf σ := fun g hg σ ↦ by
    apply Subtype.ext
    rw [hsf_val, hsf_val]
    have hmem : ∀ w, w ∈ (Γ.davisCubeMulOrderIso g σ).val ↔ ∃ x ∈ σ.val, g * x = w := fun _ ↦
      Finset.mem_image
    ext q
    simp only [Finset.mem_image, hmem]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hq⟩ ↦ ⟨x, hx, by rw [← hq, Γ.davisQuotientProj_mul_mem Λ hg]⟩,
      fun ⟨x, hx, hq⟩ ↦ ⟨g * x, ⟨x, hx, rfl⟩, by rw [Γ.davisQuotientProj_mul_mem Λ hg, hq]⟩⟩
  have hmap_smul : ∀ (g : Γ.RightAngledCoxeterGroup) (hg : g ∈ Λ) (e : Γ.DavisComplexSpace),
      Γ.davisQuotientRealizationMap Λ (Γ.davisComplexTranslate g e) =
        Γ.davisQuotientRealizationMap Λ e := by
    intro g hg e
    apply Subtype.ext
    rw [davisQuotientRealizationMap, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
    have htrans_val : (Γ.davisComplexTranslate g e).val =
        Finsupp.mapDomain (Γ.davisCubeMulOrderIso g) e.val := by
      rw [davisComplexTranslate, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
        AbstractSimplicialComplex.coe_orderComplexMap]
      rfl
    rw [htrans_val, ← Finsupp.mapDomain_comp]
    congr 1
    funext σ
    exact hsf_mul g hg σ
  have hfib : ∀ {e₁ e₂ : Γ.DavisComplexSpace},
      Γ.davisQuotientRealizationMap Λ e₁ = Γ.davisQuotientRealizationMap Λ e₂ ↔
        e₁ ∈ MulAction.orbit Λ e₂ := by
    intro e₁ e₂
    constructor
    · intro heq
      have hsup : (e₁.val.support : Finset _).image sf = (e₂.val.support : Finset _).image sf := by
        have h1 := PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap (f := sf) e₁
        have h2 := PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap (f := sf) e₂
        have hval := congrArg (fun z : Γ.DavisQuotientSpace Λ ↦ z.val.support) heq
        change ((Γ.davisQuotientSimplicialMap Λ).realizationMap e₁).val.support =
          ((Γ.davisQuotientSimplicialMap Λ).realizationMap e₂).val.support at hval
        simpa [sf, h1, h2] using hval
      have hs₁ := K.support_mem e₁
      have hs₂ := K.support_mem e₂
      rw [AbstractSimplicialComplex.mem_orderComplex_iff] at hs₁ hs₂
      obtain ⟨σ₁_max, hσ₁_max, hmax1⟩ := e₁.val.support.exists_max_image (fun σ ↦ σ.val.card) hs₁.1
      obtain ⟨σ₂_max, hσ₂_max, hmax2⟩ := e₂.val.support.exists_max_image (fun σ ↦ σ.val.card) hs₂.1
      have hle1 : ∀ σ ∈ e₁.val.support, σ ≤ σ₁_max := fun σ hσ ↦
        (hs₁.2.total hσ hσ₁_max).elim id fun h ↦
          le_of_eq (Subtype.ext (Finset.eq_of_subset_of_card_le h (hmax1 σ hσ))).symm
      have hle2 : ∀ σ ∈ e₂.val.support, σ ≤ σ₂_max := fun σ hσ ↦
        (hs₂.2.total hσ hσ₂_max).elim id fun h ↦
          le_of_eq (Subtype.ext (Finset.eq_of_subset_of_card_le h (hmax2 σ hσ))).symm
      have hq_eq : sf σ₁_max = sf σ₂_max := by
        have hmem2 : sf σ₁_max ∈ (e₂.val.support : Finset _).image sf := by
          rw [← hsup]; exact Finset.mem_image_of_mem _ hσ₁_max
        have hmem1 : sf σ₂_max ∈ (e₁.val.support : Finset _).image sf := by
          rw [hsup]; exact Finset.mem_image_of_mem _ hσ₂_max
        obtain ⟨σ₂', hσ₂', h2eq⟩ := Finset.mem_image.mp hmem2
        obtain ⟨σ₁', hσ₁', h1eq⟩ := Finset.mem_image.mp hmem1
        have hsf_mono : Monotone sf := fun a b hab ↦ by
          rw [← Subtype.coe_le_coe, hsf_val, hsf_val]
          exact Finset.image_subset_image hab
        have h1le : sf σ₁_max ≤ sf σ₂_max := h2eq ▸ hsf_mono (hle2 σ₂' hσ₂')
        have h2le : sf σ₂_max ≤ sf σ₁_max := h1eq ▸ hsf_mono (hle1 σ₁' hσ₁')
        exact le_antisymm h1le h2le
      have him_eq : σ₁_max.val.image (Γ.davisQuotientProj Λ) =
          σ₂_max.val.image (Γ.davisQuotientProj Λ) := by
        rw [← hsf_val σ₁_max, ← hsf_val σ₂_max, hq_eq]
      obtain ⟨g, hg, hgsub⟩ := Γ.exists_smul_subset_of_image_subset hnorm hr
        σ₂_max.property σ₁_max.property him_eq.symm.subset
      have hcard : σ₂_max.val.card = σ₁_max.val.card := by
        have h1 := Finset.card_image_of_injOn
          (Γ.injOn_davisQuotientProj_davisCube htf σ₁_max.property)
        have h2 := Finset.card_image_of_injOn
          (Γ.injOn_davisQuotientProj_davisCube htf σ₂_max.property)
        rw [← h1, ← h2, him_eq]
      have hgsub_eq : σ₂_max.val.image (fun x ↦ g * x) = σ₁_max.val :=
        Finset.eq_of_subset_of_card_le hgsub
          (by rw [Finset.card_image_of_injective _ (mul_right_injective g), hcard])
      have hmax_iso : Γ.davisCubeMulOrderIso g σ₂_max = σ₁_max := Subtype.ext hgsub_eq
      let e₂' : Γ.DavisComplexSpace := Γ.davisComplexTranslate g e₂
      have he₂'_eq : Γ.davisQuotientRealizationMap Λ e₁ = Γ.davisQuotientRealizationMap Λ e₂' :=
        heq.trans (hmap_smul g hg e₂).symm
      have he₂'_sub : ∀ σ ∈ e₂'.val.support, σ ≤ σ₁_max := by
        intro σ hσ
        have htrans_val : e₂'.val = Finsupp.mapDomain (Γ.davisCubeMulOrderIso g) e₂.val := by
          change (Γ.davisComplexTranslate g e₂).val = _
          rw [davisComplexTranslate, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
            AbstractSimplicialComplex.coe_orderComplexMap]
          rfl
        have hσ_supp : σ ∈ (Finsupp.mapDomain (Γ.davisCubeMulOrderIso g) e₂.val).support :=
          htrans_val ▸ hσ
        have him_supp := Finsupp.mapDomain_support hσ_supp
        rw [Finset.mem_image] at him_supp
        obtain ⟨σ₀, hσ₀, rfl⟩ := him_supp
        exact hmax_iso ▸ (Γ.davisCubeMulOrderIso g).monotone (hle2 σ₀ hσ₀)
      let S_sub : Set {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes} :=
        {σ | σ ≤ σ₁_max}
      have hsf_injOn : Set.InjOn sf S_sub := by
        intro a ha b hb hab
        have him : a.val.image (Γ.davisQuotientProj Λ) = b.val.image (Γ.davisQuotientProj Λ) := by
          rw [← hsf_val a, ← hsf_val b, hab]
        exact Subtype.ext (Finset.Subset.antisymm
          (hsub_of_image_sub σ₁_max.property ha hb him.subset)
          (hsub_of_image_sub σ₁_max.property hb ha him.symm.subset))
      refine ⟨⟨g, hg⟩, Subtype.ext ?_⟩
      ext σ
      change e₂'.val σ = e₁.val σ
      by_cases hσ : σ ∈ S_sub
      · have hval : Finsupp.mapDomain sf e₁.val (sf σ) = Finsupp.mapDomain sf e₂'.val (sf σ) := by
          have := congrArg (fun z : Γ.DavisQuotientSpace Λ ↦ z.val (sf σ)) he₂'_eq
          change ((Γ.davisQuotientSimplicialMap Λ).realizationMap e₁).val (sf σ) =
            ((Γ.davisQuotientSimplicialMap Λ).realizationMap e₂').val (sf σ) at this
          simpa only [sf, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val] using this
        rw [Finsupp.mapDomain_apply' S_sub e₁.val hle1 hsf_injOn hσ,
          Finsupp.mapDomain_apply' S_sub e₂'.val he₂'_sub hsf_injOn hσ] at hval
        exact hval.symm
      · have h1 : σ ∉ e₁.val.support := fun hs ↦ hσ (hle1 σ hs)
        have h2 : σ ∉ e₂'.val.support := fun hs ↦ hσ (he₂'_sub σ hs)
        rw [Finsupp.notMem_support_iff.mp h2, Finsupp.notMem_support_iff.mp h1]
    · rintro ⟨⟨g, hg⟩, rfl⟩
      change Γ.davisQuotientRealizationMap Λ (Γ.davisComplexTranslate g e₂) =
        Γ.davisQuotientRealizationMap Λ e₂
      exact hmap_smul g hg e₂
  refine ⟨hquot, ?_, hfib, fun e ↦ ?_⟩
  · infer_instance
  · obtain ⟨σ₀, hσ₀⟩ := ((AbstractSimplicialComplex.mem_orderComplex_iff).mp (K.support_mem e)).1
    have hσ₀_pos : 0 < e.val σ₀ := by
      simpa only [Finsupp.mem_support_iff, lt_iff_le_and_ne] using
        ⟨AbstractSimplicialComplex.Realization.nonneg K e σ₀,
          ne_comm.mp (Finsupp.mem_support_iff.mp hσ₀)⟩
    let U : Set Γ.DavisComplexSpace := {y | 0 < y.val σ₀}
    have hUopen : IsOpen U := isOpen_Ioi.preimage
      ((continuous_apply σ₀).comp (AbstractSimplicialComplex.continuous_realization_coe K))
    refine ⟨U, hUopen.mem_nhds hσ₀_pos, fun ⟨g, hg⟩ ⟨_, ⟨y, hy, rfl⟩, hgy⟩ ↦ ?_⟩
    have hgy_pos : 0 < ((⟨g, hg⟩ : Λ) • y).val σ₀ := hgy
    have hy_sup : (Γ.davisCubeMulOrderIso g).symm σ₀ ∈ y.val.support := by
      rw [Finsupp.mem_support_iff]
      intro h0
      change 0 < (Γ.davisComplexTranslate g y).val σ₀ at hgy_pos
      rw [davisComplexTranslate_val, h0] at hgy_pos
      exact lt_irrefl 0 hgy_pos
    have hσ₀_sup : σ₀ ∈ y.val.support := Finsupp.mem_support_iff.mpr (ne_of_gt hy)
    have hchain := (AbstractSimplicialComplex.mem_orderComplex_iff.mp (K.support_mem y)).2
    have hcard : ((Γ.davisCubeMulOrderIso g).symm σ₀).val.card = σ₀.val.card :=
      Finset.card_image_of_injective σ₀.val (mul_right_injective g⁻¹)
    have hsub_eq : (Γ.davisCubeMulOrderIso g).symm σ₀ = σ₀ := by
      rcases hchain.total hy_sup hσ₀_sup with hle | hle
      · exact Subtype.ext (Finset.eq_of_subset_of_card_le hle hcard.ge)
      · exact Subtype.ext (Finset.eq_of_subset_of_card_le hle hcard.le).symm
    obtain ⟨w, hw⟩ := Γ.nonempty_of_mem_davisCubes σ₀.property
    have hw_mem : g⁻¹ * w ∈ σ₀.val := by
      rw [← hsub_eq]
      exact Finset.mem_image_of_mem _ hw
    have hg1 : g = 1 := by
      have := Γ.injOn_davisQuotientProj_davisCube htf σ₀.property hw_mem hw
        (Γ.davisQuotientProj_mul_mem Λ (Subgroup.inv_mem _ hg) w)
      exact inv_eq_one.mp (mul_right_cancel (this.trans (one_mul w).symm))
    exact Subtype.ext hg1

/-- **Cohomology of the quotient CW complex `|D_Γ / Λ|` equals group cohomology of `Λ`**:
for any finite simple graph `Γ` on `V : Type`, any torsion-free finite-index normal subgroup `Λ`
avoiding nontrivial elements of length `≤ 2 * Nat.card V`, and any `ℤ`-module `M`,
`Hⁿ(|D_Γ / Λ|; M) ≅ Hⁿ(Λ, M)`. -/
def singularCohomologyQuotientIsoGroupCohomology {V : Type} (Γ : SimpleGraph V) [Finite V]
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    (M : Type) [AddCommGroup M] (n : ℕ) :
    (TopCat.of (Γ.DavisQuotientSpace Λ)).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ M) n ≅
      groupCohomology (Rep.trivial ℤ Λ M) n := by
  have := Γ.contractibleSpace_realization_davisCubes
  exact (Γ.isQuotientCoveringMap_davisQuotient hnorm htf hr).singularCohomologyIsoGroupCohomology
    (E := TopCat.of Γ.DavisComplexSpace) (B := TopCat.of (Γ.DavisQuotientSpace Λ))
    (p := TopCat.ofHom (Γ.davisQuotientRealizationMap Λ)) ℤ M n

/-- **Nontriviality transfer between quotient singular cohomology and group cohomology**:
`Hⁿ(|D_Γ / Λ|; M)` is nonzero iff `Hⁿ(Λ, M)` is nonzero. -/
theorem singularCohomology_quotient_ne_zero {V : Type} (Γ : SimpleGraph V) [Finite V]
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    (M : Type) [AddCommGroup M] (n : ℕ) :
    ¬ Limits.IsZero ((TopCat.of (Γ.DavisQuotientSpace Λ)).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ M) n) ↔
      ¬ Limits.IsZero (groupCohomology (Rep.trivial ℤ Λ M) n) := by
  have e := Γ.singularCohomologyQuotientIsoGroupCohomology hnorm htf hr M n
  exact not_congr ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

end QuotientCovering

end SimpleGraph

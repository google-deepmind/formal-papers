module

public import PaperLib.AlgebraicTopology.SimplicialComplex.KuhnTriangulation.Pseudomanifold

import PaperLib.AlgebraicTopology.SimplicialComplex.KuhnTriangulation.Boundary
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Pseudomanifold Sperner Parity, Sperner's Lemma, and Closed-Cover Intersection

Panchromatic simplices, Sperner doors, and Sperner grid colorings; general door-counting Sperner
parity reduction on finite weak $d$-pseudomanifolds; the strong odd-parity form of Sperner's lemma
on the Freudenthal–Kuhn complex $\mathcal{K}_{d, N}$; the closed Sperner cover intersection theorem
on the standard geometric $d$-simplex $\Delta^d$; and concrete $V_{1, 2}$ separation witnesses.

## Main declarations

- `IsPanchromatic`, `IsSpernerDoor`, `IsSpernerColoring`: panchromatic $(d + 1)$-vertex subsets,
  $d$-vertex Sperner doors, and Sperner grid colorings on `CumulativeGridPoint d N`.
- `ncard_facetDoors_isSpernerDoor_of_isPanchromatic`,
  `ncard_facetDoors_isSpernerDoor_of_not_isPanchromatic`,
  `odd_ncard_facetDoors_isSpernerDoor_iff`: local Sperner door counts on $(d + 1)$-element subsets
  ($1$ when panchromatic, $0$ or $2$ otherwise).
- `PreAbstractSimplicialComplex.ncard_isPanchromatic_mod_two_eq`,
  `PreAbstractSimplicialComplex.odd_ncard_isPanchromatic_iff`: global Sperner parity reduction on
  any finite weak $d$-pseudomanifold ($1 \le d$).
- `PreAbstractSimplicialComplex.odd_ncard_isPanchromatic_kuhnComplex`,
  `PreAbstractSimplicialComplex.exists_isPanchromatic_kuhnComplex`: Sperner's odd-parity lemma and
  panchromatic $d$-simplex existence on $\mathcal{K}_{d, N}$ ($1 \le N$).
- `nonempty_iInter_of_isClosed_sperner_cover`,
  `Convexity.StdSimplex.nonempty_iInter_of_isClosed_sperner_cover`: closed Sperner cover
  intersection theorems on $\Delta^d$ (both in ambient weight-vector coordinates and on
  `Convexity.StdSimplex ℝ (Fin (d + 1))`).
- `minPosColoring`, `ncard_isPanchromatic_minPosColoring_one_two`,
  `ncard_isPanchromatic_const_zero_one_two`: concrete $V_{1, 2}$ Sperner versus non-Sperner
  witnesses.
-/

@[expose] public section

section Definitions

/-- A finite subset $\sigma \subseteq \iota$ is $c$-panchromatic for a coloring
$c : \iota \to \mathrm{Fin}(d + 1)$ if $\lvert\sigma\rvert = d + 1$ and
$c(\sigma) = \mathrm{Fin}(d + 1)$. -/
def IsPanchromatic {ι : Type*} (d : ℕ) (c : ι → Fin (d + 1)) (σ : Finset ι) : Prop :=
  σ.card = d + 1 ∧ c '' (σ : Set ι) = Set.univ

/-- Definitional characterization of `IsPanchromatic d c σ`. -/
theorem isPanchromatic_def {ι : Type*} (d : ℕ) (c : ι → Fin (d + 1)) (σ : Finset ι) :
    IsPanchromatic d c σ ↔ σ.card = d + 1 ∧ c '' (σ : Set ι) = Set.univ := by rfl

/-- Characterization of `IsPanchromatic d c σ`: `σ` has cardinality `d + 1` and its image under
`c` is all of `Fin (d + 1)`. -/
@[simp, grind =]
theorem isPanchromatic_iff {ι : Type*} {d : ℕ} {c : ι → Fin (d + 1)} {σ : Finset ι} :
    IsPanchromatic d c σ ↔ σ.card = d + 1 ∧ c '' (σ : Set ι) = Set.univ := by rfl

/-- Every $c$-panchromatic subset has cardinality $d + 1$. -/
theorem IsPanchromatic.card_eq {ι : Type*} {d : ℕ} {c : ι → Fin (d + 1)} {σ : Finset ι}
    (h : IsPanchromatic d c σ) : σ.card = d + 1 := h.1

/-- For a $c$-panchromatic subset $\sigma$ and any color $i \in \mathrm{Fin}(d + 1)$, there exists
$x \in \sigma$ with $c(x) = i$. -/
theorem IsPanchromatic.exists_mem_color_eq {ι : Type*} {d : ℕ} {c : ι → Fin (d + 1)}
    {σ : Finset ι} (h : IsPanchromatic d c σ) (i : Fin (d + 1)) :
    ∃ x ∈ σ, c x = i := by
  obtain ⟨x, hxσ, hcx⟩ := h.2.symm ▸ Set.mem_univ i
  exact ⟨x, hxσ, hcx⟩

/-- A finite subset $\rho \subseteq \iota$ is a $c$-Sperner door for a coloring
$c : \iota \to \mathrm{Fin}(d + 1)$ if $\lvert\rho\rvert = d$ and
$c(\rho) = \mathrm{Fin}(d + 1) \setminus \{d\}$ (where `Fin.last d` is the top color). -/
def IsSpernerDoor {ι : Type*} (d : ℕ) (c : ι → Fin (d + 1)) (ρ : Finset ι) : Prop :=
  ρ.card = d ∧ c '' (ρ : Set ι) = Set.univ \ {Fin.last d}

/-- Definitional characterization of `IsSpernerDoor d c ρ`. -/
theorem isSpernerDoor_def {ι : Type*} (d : ℕ) (c : ι → Fin (d + 1)) (ρ : Finset ι) :
    IsSpernerDoor d c ρ ↔ ρ.card = d ∧ c '' (ρ : Set ι) = Set.univ \ {Fin.last d} := by rfl

/-- Characterization of `IsSpernerDoor d c ρ`: `ρ` has cardinality `d` and its image under `c` is
`Set.univ \ {Fin.last d}`. -/
@[simp, grind =]
theorem isSpernerDoor_iff {ι : Type*} {d : ℕ} {c : ι → Fin (d + 1)} {ρ : Finset ι} :
    IsSpernerDoor d c ρ ↔ ρ.card = d ∧ c '' (ρ : Set ι) = Set.univ \ {Fin.last d} := by rfl

/-- A coloring $c : V_{d, N} \to \mathrm{Fin}(d + 1)$ is a Sperner coloring if
$w_N(z)(c(z)) > 0$ for every cumulative grid point $z \in V_{d, N}$. -/
def IsSpernerColoring (d N : ℕ) (c : CumulativeGridPoint d N → Fin (d + 1)) : Prop :=
  ∀ z : CumulativeGridPoint d N, 0 < kuhnBarycentricWeight d N z.val (c z)

/-- Definitional characterization of `IsSpernerColoring d N c`. -/
theorem isSpernerColoring_def (d N : ℕ) (c : CumulativeGridPoint d N → Fin (d + 1)) :
    IsSpernerColoring d N c ↔
      ∀ z : CumulativeGridPoint d N, 0 < kuhnBarycentricWeight d N z.val (c z) := by rfl

/-- Characterization of `IsSpernerColoring d N c`: every cumulative grid point `z` has positive
barycentric weight in color `c z`. -/
@[simp, grind =]
theorem isSpernerColoring_iff {d N : ℕ} {c : CumulativeGridPoint d N → Fin (d + 1)} :
    IsSpernerColoring d N c ↔
      ∀ z : CumulativeGridPoint d N, 0 < kuhnBarycentricWeight d N z.val (c z) := by rfl

/-- Decidability of `IsSpernerColoring d N c`. -/
instance instDecidableIsSpernerColoring (d N : ℕ)
    (c : CumulativeGridPoint d N → Fin (d + 1)) : Decidable (IsSpernerColoring d N c) :=
  inferInstanceAs (Decidable (∀ _ : CumulativeGridPoint d N, _))

/-- Zero-weight characterization of Sperner colorings: $c$ is a Sperner coloring if and only if
whenever $w_N(z)(i) = 0$, one has $c(z) \neq i$. -/
theorem isSpernerColoring_iff_ne_of_weight_eq_zero {d N : ℕ}
    {c : CumulativeGridPoint d N → Fin (d + 1)} :
    IsSpernerColoring d N c ↔
      ∀ (z : CumulativeGridPoint d N) (i : Fin (d + 1)),
        kuhnBarycentricWeight d N z.val i = 0 → c z ≠ i :=
  forall_congr' fun z ↦
    ⟨fun hpos i h0 hci ↦ by rw [hci, h0] at hpos; omega,
     fun hne ↦ by
       have hnonneg := kuhnBarycentricWeight_nonneg z (c z)
       have hnz : kuhnBarycentricWeight d N z.val (c z) ≠ 0 := fun h0 ↦ hne (c z) h0 rfl
       omega⟩

end Definitions

section PseudomanifoldSpernerParity

/-- Local Sperner door count on a panchromatic $d$-simplex ($1 \le d$): every $c$-panchromatic
$(d + 1)$-element subset $\sigma$ contains a unique $c$-Sperner door. -/
theorem ncard_facetDoors_isSpernerDoor_of_isPanchromatic {ι : Type*} {d : ℕ} (hd : 1 ≤ d)
    {c : ι → Fin (d + 1)} {σ : Finset ι} (hp : IsPanchromatic d c σ) :
    Set.ncard (PreAbstractSimplicialComplex.facetDoors (IsSpernerDoor d c) d σ) = 1 := by
  classical
  let f : σ → Fin (d + 1) := fun x ↦ c x.val
  have hfsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨x, hxσ, hcx⟩ := hp.exists_mem_color_eq y
    exact ⟨⟨x, hxσ⟩, hcx⟩
  have hfinj : Function.Injective f := by
    have hcard : Fintype.card σ = Fintype.card (Fin (d + 1)) := by simp [hp.1]
    exact ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hfsurj, hcard⟩).1
  obtain ⟨x₀, hx₀⟩ := hfsurj (Fin.last d)
  suffices hset : PreAbstractSimplicialComplex.facetDoors (IsSpernerDoor d c) d σ =
      {σ.erase x₀.val} by
    rw [hset, Set.ncard_singleton]
  ext ρ
  rw [PreAbstractSimplicialComplex.mem_facetDoors_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hρσ, hρcard, -, hρimg⟩
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_sdiff_of_subset hρσ, hp.1, hρcard]; omega : (σ \ ρ).card = 1)
    obtain ⟨hxσ, hxρ⟩ := Finset.mem_sdiff.mp (hx.symm ▸ Finset.mem_singleton_self x)
    have hρ_eq : ρ = σ.erase x := Finset.eq_of_subset_of_card_le
      (fun y hy ↦ Finset.mem_erase.mpr ⟨fun hyx ↦ hxρ (hyx ▸ hy), hρσ hy⟩)
      (by rw [Finset.card_erase_of_mem hxσ, hp.1]; omega)
    have hcx_not : c x ∉ c '' (ρ : Set ι) := fun ⟨y, hyρ, hcy⟩ ↦ by
      have heq : y = x := congrArg Subtype.val (hfinj (a₁ := ⟨y, hρσ hyρ⟩) (a₂ := ⟨x, hxσ⟩) hcy)
      exact hxρ (heq ▸ hyρ)
    rw [hρimg, Set.mem_sdiff, Set.mem_singleton_iff] at hcx_not
    have hcx_last : c x = Fin.last d := by
      by_contra hne; exact hcx_not ⟨Set.mem_univ _, hne⟩
    have hxx₀ : x = x₀.val := congrArg Subtype.val
      (hfinj (a₁ := ⟨x, hxσ⟩) (a₂ := x₀) (hcx_last.trans hx₀.symm))
    exact hxx₀ ▸ hρ_eq
  · rintro rfl
    have hcard : (σ.erase x₀.val).card = d := by
        rw [Finset.card_erase_of_mem x₀.property, hp.1]; omega
    refine ⟨Finset.erase_subset x₀.val σ, hcard, hcard, ?_⟩
    ext y
    simp only [Finset.coe_erase, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
      Finset.mem_coe, Set.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨hzσ, hzx₀⟩, rfl⟩ hlast
      exact hzx₀ (congrArg Subtype.val
        (hfinj (a₁ := ⟨z, hzσ⟩) (a₂ := x₀) (hlast.trans hx₀.symm)))
    · intro hy_ne
      obtain ⟨z, rfl⟩ := hfsurj y
      exact ⟨z.val, ⟨z.property, fun hz ↦ hy_ne (Subtype.ext hz ▸ hx₀)⟩, rfl⟩

/-- Local Sperner door count on a non-panchromatic $d$-simplex ($1 \le d$): if $\lvert\sigma\rvert =
d + 1$ and $\sigma$ is not $c$-panchromatic, then $\sigma$ contains either $0$ or $2$ $c$-Sperner
doors. -/
theorem ncard_facetDoors_isSpernerDoor_of_not_isPanchromatic {ι : Type*} {d : ℕ} (hd : 1 ≤ d)
    {c : ι → Fin (d + 1)} {σ : Finset ι} (hcard : σ.card = d + 1)
    (hnp : ¬ IsPanchromatic d c σ) :
    Set.ncard (PreAbstractSimplicialComplex.facetDoors (IsSpernerDoor d c) d σ) = 0 ∨
      Set.ncard (PreAbstractSimplicialComplex.facetDoors (IsSpernerDoor d c) d σ) = 2 := by
  classical
  have himg_ne : c '' (σ : Set ι) ≠ Set.univ := fun hu ↦ hnp ⟨hcard, hu⟩
  by_cases hsub : Set.univ \ {Fin.last d} ⊆ c '' (σ : Set ι)
  · right
    have himg_eq : c '' (σ : Set ι) = Set.univ \ {Fin.last d} := by
      refine Set.Subset.antisymm (fun y hy ↦ ⟨Set.mem_univ y, fun hylast ↦ himg_ne ?_⟩) hsub
      subst hylast
      refine Set.Subset.antisymm (Set.subset_univ _) fun z _ ↦ ?_
      exact if hz : z = Fin.last d then hz ▸ hy else hsub ⟨Set.mem_univ z, hz⟩
    let U : Finset (Fin (d + 1)) := Finset.univ.erase (Fin.last d)
    have hUcard : U.card = d := by simp [U]
    have hpos : ∀ y ∈ U, 1 ≤ (σ.filter fun x ↦ c x = y).card := fun y hy ↦ by
      have hy_mem : y ∈ c '' (σ : Set ι) := by
        rw [himg_eq]; exact ⟨Set.mem_univ y, (Finset.mem_erase.mp hy).1⟩
      obtain ⟨x, hxσ, rfl⟩ := hy_mem
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxσ, rfl⟩⟩
    have hsum_fib : ∑ y ∈ U, (σ.filter fun x ↦ c x = y).card = σ.card := by
      rw [← Finset.card_biUnion
        (fun y₁ _ y₂ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2))]
      refine congrArg Finset.card (Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hxσ ↦ ?_))
      · obtain ⟨y, _, hxy⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_filter.mp hxy).1
      · have hcx : c x ∈ c '' (σ : Set ι) := ⟨x, hxσ, rfl⟩
        rw [himg_eq] at hcx
        exact Finset.mem_biUnion.mpr ⟨c x, Finset.mem_erase.mpr ⟨hcx.2, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨hxσ, rfl⟩⟩
    have hsum_sub : ∑ y ∈ U, ((σ.filter fun x ↦ c x = y).card - 1) = 1 := by
      have hadd : ∑ y ∈ U, (((σ.filter fun x ↦ c x = y).card - 1) + 1) = σ.card :=
        (Finset.sum_congr rfl fun y hy ↦ Nat.sub_add_cancel (hpos y hy)).trans hsum_fib
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hUcard, hcard] at hadd
      omega
    have hex : ∃ q ∈ U, (σ.filter fun x ↦ c x = q).card - 1 ≠ 0 := by
      by_contra hall; push Not at hall; rw [Finset.sum_eq_zero hall] at hsum_sub; omega
    obtain ⟨q, hqU, hq_ne⟩ := hex
    have hq_rest : ∀ y ∈ U.erase q, (σ.filter fun x ↦ c x = y).card - 1 = 0 := by
      have hsplit := Finset.add_sum_erase U (fun y ↦ (σ.filter fun x ↦ c x = y).card - 1) hqU
      rw [hsum_sub] at hsplit
      have := Nat.pos_of_ne_zero hq_ne
      exact Finset.sum_eq_zero_iff.mp (by omega)
    have hq_card : (σ.filter fun x ↦ c x = q).card = 2 := by
      have hsplit := Finset.add_sum_erase U (fun y ↦ (σ.filter fun x ↦ c x = y).card - 1) hqU
      rw [hsum_sub, Finset.sum_eq_zero hq_rest, add_zero] at hsplit
      have := hpos q hqU; omega
    obtain ⟨x₁, x₂, hx12, hfib_eq⟩ := Finset.card_eq_two.mp hq_card
    have hx1_mem : x₁ ∈ σ ∧ c x₁ = q := Finset.mem_filter.mp
      (hfib_eq ▸ Finset.mem_insert_self x₁ {x₂})
    have hx2_mem : x₂ ∈ σ ∧ c x₂ = q := Finset.mem_filter.mp
      (hfib_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂))
    suffices hset : PreAbstractSimplicialComplex.facetDoors (IsSpernerDoor d c) d σ =
        {σ.erase x₁, σ.erase x₂} by
      rw [hset, Set.ncard_pair (fun h ↦ hx12 ((Finset.erase_inj σ hx1_mem.1).mp h))]
    ext ρ
    rw [PreAbstractSimplicialComplex.mem_facetDoors_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hρσ, hρcard, -, hρimg⟩
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_sdiff_of_subset hρσ, hcard, hρcard]; omega : (σ \ ρ).card = 1)
      obtain ⟨hxσ, hxρ⟩ := Finset.mem_sdiff.mp (hx.symm ▸ Finset.mem_singleton_self x)
      have hρ_eq : ρ = σ.erase x := Finset.eq_of_subset_of_card_le
        (fun y hy ↦ Finset.mem_erase.mpr ⟨fun hyx ↦ hxρ (hyx ▸ hy), hρσ hy⟩)
        (by rw [Finset.card_erase_of_mem hxσ, hcard]; omega)
      have hcx_mem : c x ∈ c '' (ρ : Set ι) := by rw [hρimg, ← himg_eq]; exact ⟨x, hxσ, rfl⟩
      obtain ⟨z, hzρ, hcz⟩ := hcx_mem
      have hzx : z ≠ x := fun h ↦ hxρ (h ▸ hzρ)
      have hcxU : c x ∈ U := by
        have h1 : c x ∈ c '' (σ : Set ι) := ⟨x, hxσ, rfl⟩
        rw [himg_eq] at h1; exact Finset.mem_erase.mpr ⟨h1.2, Finset.mem_univ _⟩
      have hcx_eq_q : c x = q := by
        by_contra hneq
        have hzero := hq_rest (c x) (Finset.mem_erase.mpr ⟨hneq, hcxU⟩)
        have htwo : 2 ≤ (σ.filter fun w ↦ c w = c x).card := by
          rw [← Finset.card_pair hzx]
          refine Finset.card_le_card fun w hw ↦ ?_
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Finset.mem_filter.mpr ⟨hρσ hzρ, hcz⟩
          · rw [Finset.mem_singleton.mp hw']; exact Finset.mem_filter.mpr ⟨hxσ, rfl⟩
        omega
      rcases Finset.mem_insert.mp (hfib_eq ▸ Finset.mem_filter.mpr ⟨hxσ, hcx_eq_q⟩) with rfl | hx2
      · exact Or.inl hρ_eq
      · exact Or.inr (Finset.mem_singleton.mp hx2 ▸ hρ_eq)
    · have herase_door : ∀ {x u : ι}, x ∈ σ → u ∈ σ → x ≠ u → c x = q → c u = q →
          σ.erase x ⊆ σ ∧ (σ.erase x).card = d ∧ IsSpernerDoor d c (σ.erase x) := by
        intro x u hxσ huσ hxu hcx hcu
        have hc_er : (σ.erase x).card = d := by rw [Finset.card_erase_of_mem hxσ, hcard]; omega
        refine ⟨Finset.erase_subset x σ, hc_er, hc_er, ?_⟩
        refine Set.Subset.antisymm ?_ fun y hy ↦ ?_
        · rw [← himg_eq]; exact Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset x σ))
        · rw [← himg_eq] at hy
          obtain ⟨w, hwσ, rfl⟩ := hy
          by_cases hwx : w = x
          · subst hwx
            exact ⟨u, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxu.symm, huσ⟩), hcu.trans hcx.symm⟩
          · exact ⟨w, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwx, hwσ⟩), rfl⟩
      rintro (rfl | rfl)
      · exact herase_door hx1_mem.1 hx2_mem.1 hx12 hx1_mem.2 hx2_mem.2
      · exact herase_door hx2_mem.1 hx1_mem.1 hx12.symm hx2_mem.2 hx1_mem.2
  · left
    have hemp : PreAbstractSimplicialComplex.facetDoors (IsSpernerDoor d c) d σ = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ρ hρ ↦ hsub ?_
      rw [PreAbstractSimplicialComplex.mem_facetDoors_iff] at hρ
      rw [← hρ.2.2.2]
      exact Set.image_mono (Finset.coe_subset.mpr hρ.1)
    rw [hemp, Set.ncard_empty]

/-- Every non-panchromatic $(d + 1)$-element subset ($1 \le d$) contains an even number of
$c$-Sperner doors. -/
theorem even_ncard_facetDoors_isSpernerDoor_of_not_isPanchromatic {ι : Type*} {d : ℕ} (hd : 1 ≤ d)
    {c : ι → Fin (d + 1)} {σ : Finset ι} (hcard : σ.card = d + 1)
    (hnp : ¬ IsPanchromatic d c σ) :
    Even (Set.ncard (PreAbstractSimplicialComplex.facetDoors (IsSpernerDoor d c) d σ)) := by
  rcases ncard_facetDoors_isSpernerDoor_of_not_isPanchromatic hd hcard hnp with h0 | h2 <;> simp [*]

/-- For $1 \le d$ and $\lvert\sigma\rvert = d + 1$, the number of $c$-Sperner doors in $\sigma$ is
odd if and only if $\sigma$ is $c$-panchromatic. -/
theorem odd_ncard_facetDoors_isSpernerDoor_iff {ι : Type*} {d : ℕ} (hd : 1 ≤ d)
    {c : ι → Fin (d + 1)} {σ : Finset ι} (hcard : σ.card = d + 1) :
    Odd (Set.ncard (PreAbstractSimplicialComplex.facetDoors (IsSpernerDoor d c) d σ)) ↔
      IsPanchromatic d c σ := by
  constructor
  · intro hodd
    by_contra hnp
    exact (Nat.not_odd_iff_even.mpr
      (even_ncard_facetDoors_isSpernerDoor_of_not_isPanchromatic hd hcard hnp)) hodd
  · intro hp
    rw [ncard_facetDoors_isSpernerDoor_of_isPanchromatic hd hp]
    exact odd_one

namespace PreAbstractSimplicialComplex

/-- Global pseudomanifold Sperner parity reduction: on any finite weak $d$-pseudomanifold $K$
($1 \le d$) and for any coloring $c : \iota \to \mathrm{Fin}(d + 1)$, the number of $c$-panchromatic
$d$-simplices in $K$ is congruent modulo $2$ to the number of boundary $d$-ridges of $K$ that are
$c$-Sperner doors. -/
theorem ncard_isPanchromatic_mod_two_eq {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) (hK : K.IsWeakPseudomanifold d) (hfin : K.faces.Finite)
    (c : ι → Fin (d + 1)) :
    Set.ncard {σ : Finset ι | σ ∈ K ∧ IsPanchromatic d c σ} % 2 =
      Set.ncard {ρ : Finset ι | K.IsBoundaryRidge d ρ ∧ IsSpernerDoor d c ρ} % 2 := by
  have hset : {σ : Finset ι | σ ∈ K ∧ IsPanchromatic d c σ} =
      {σ : Finset ι | σ ∈ K ∧ σ.card = d + 1 ∧
        Odd (Set.ncard (facetDoors (IsSpernerDoor d c) d σ))} := by
    ext σ
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨hσK, hp⟩ ↦ ⟨hσK, hp.1, (odd_ncard_facetDoors_isSpernerDoor_iff hd hp.1).mpr hp⟩,
      fun ⟨hσK, hc, hodd⟩ ↦ ⟨hσK, (odd_ncard_facetDoors_isSpernerDoor_iff hd hc).mp hodd⟩⟩
  rw [hset, ncard_odd_facetDoors_mod_two_eq hd hK hfin (IsSpernerDoor d c)]

/-- Parity equivalence form of global pseudomanifold Sperner reduction: on a finite weak
$d$-pseudomanifold $K$ ($1 \le d$), $K$ contains an odd number of $c$-panchromatic $d$-simplices if
and only if $K$ has an odd number of boundary $c$-Sperner doors. -/
theorem odd_ncard_isPanchromatic_iff {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) (hK : K.IsWeakPseudomanifold d) (hfin : K.faces.Finite)
    (c : ι → Fin (d + 1)) :
    Odd (Set.ncard {σ : Finset ι | σ ∈ K ∧ IsPanchromatic d c σ}) ↔
      Odd (Set.ncard {ρ : Finset ι | K.IsBoundaryRidge d ρ ∧ IsSpernerDoor d c ρ}) := by
  rw [Nat.odd_iff, Nat.odd_iff, ncard_isPanchromatic_mod_two_eq hd hK hfin c]

end PreAbstractSimplicialComplex

end PseudomanifoldSpernerParity

section SpernersLemmaAndClosedCover

private def spernerRestrictTop {d N : ℕ}
    {c : CumulativeGridPoint (d + 1) N → Fin (d + 2)} (hc : IsSpernerColoring (d + 1) N c)
    (z : CumulativeGridPoint d N) : Fin (d + 1) :=
  ⟨(c (cumulativeGridPointSnoc z) : ℕ), by
    have hne : c (cumulativeGridPointSnoc z) ≠ Fin.last (d + 1) :=
      isSpernerColoring_iff_ne_of_weight_eq_zero.mp hc (cumulativeGridPointSnoc z)
        (Fin.last (d + 1)) (kuhnBarycentricWeight_cumulativeGridPointSnoc_last z)
    exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (c (cumulativeGridPointSnoc z)).isLt)
      (Fin.val_ne_of_ne hne)⟩

private lemma castSucc_spernerRestrictTop {d N : ℕ}
    {c : CumulativeGridPoint (d + 1) N → Fin (d + 2)} (hc : IsSpernerColoring (d + 1) N c)
    (z : CumulativeGridPoint d N) :
    (spernerRestrictTop hc z).castSucc = c (cumulativeGridPointSnoc z) := rfl

private lemma isSpernerColoring_spernerRestrictTop {d N : ℕ}
    {c : CumulativeGridPoint (d + 1) N → Fin (d + 2)} (hc : IsSpernerColoring (d + 1) N c) :
    IsSpernerColoring d N (spernerRestrictTop hc) := fun z ↦ by
  have h := hc (cumulativeGridPointSnoc z)
  rwa [← castSucc_spernerRestrictTop hc z, kuhnBarycentricWeight_cumulativeGridPointSnoc_castSucc]
    at h

private lemma isSpernerDoor_image_snoc_iff {d N : ℕ}
    {c : CumulativeGridPoint (d + 1) N → Fin (d + 2)} (hc : IsSpernerColoring (d + 1) N c)
    {σ' : Finset (CumulativeGridPoint d N)} :
    IsSpernerDoor (d + 1) c (σ'.image cumulativeGridPointSnoc) ↔
      IsPanchromatic d (spernerRestrictTop hc) σ' := by
  have hinj := cumulativeGridPointSnoc_injective d N
  rw [isSpernerDoor_iff, isPanchromatic_iff, Finset.card_image_of_injective _ hinj,
    Finset.coe_image, ← Set.image_comp]
  refine and_congr_right fun _ ↦ ?_
  have hcomp : c ∘ cumulativeGridPointSnoc = Fin.castSucc ∘ spernerRestrictTop hc :=
    funext fun z ↦ (castSucc_spernerRestrictTop hc z).symm
  rw [hcomp, Set.image_comp]
  constructor
  · intro himg
    ext y
    simp only [Set.mem_univ, iff_true]
    have hy : y.castSucc ∈ Fin.castSucc '' (spernerRestrictTop hc '' (σ' : Set _)) := by
      rw [himg]; exact ⟨Set.mem_univ _, Fin.castSucc_ne_last y⟩
    obtain ⟨y', hy', heq⟩ := hy
    exact (Fin.castSucc_injective (d + 1) heq) ▸ hy'
  · intro huniv
    rw [huniv, Set.image_univ]
    ext w
    simp only [Set.mem_range, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    refine ⟨by rintro ⟨y, rfl⟩; exact Fin.castSucc_ne_last y, fun hw ↦ ?_⟩
    exact ⟨⟨w.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ w.isLt) (Fin.val_ne_of_ne hw)⟩, rfl⟩

namespace PreAbstractSimplicialComplex

/-- **Sperner's odd-parity lemma**: for every dimension $d \in \mathbb{N}$, every resolution
$1 \le N$, and every Sperner coloring $c : V_{d, N} \to \mathrm{Fin}(d + 1)$, the number of
$c$-panchromatic $d$-simplices in the Freudenthal–Kuhn complex $\mathcal{K}_{d, N}$ is odd. -/
theorem odd_ncard_isPanchromatic_kuhnComplex {d N : ℕ} (hN : 1 ≤ N)
    {c : CumulativeGridPoint d N → Fin (d + 1)} (hc : IsSpernerColoring d N c) :
    Odd (Set.ncard {σ : Finset (CumulativeGridPoint d N) |
      σ ∈ kuhnComplex d N ∧ IsPanchromatic d c σ}) := by
  induction d with
  | zero =>
    have hset : {σ : Finset (CumulativeGridPoint 0 N) |
        σ ∈ kuhnComplex 0 N ∧ IsPanchromatic 0 c σ} = {{default}} := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hσK, -⟩
        exact Set.mem_singleton_iff.mp (faces_kuhnComplex_zero_dim N ▸ hσK)
      · rintro rfl
        have hmem : ({(default : CumulativeGridPoint 0 N)} : Finset _) ∈ kuhnComplex 0 N := by
          change _ ∈ (kuhnComplex 0 N).faces; rw [faces_kuhnComplex_zero_dim]; rfl
        refine ⟨hmem, by simp, ?_⟩
        refine Set.Subset.antisymm (Set.subset_univ _) fun i _ ↦ ?_
        exact ⟨default, by simp, Fin.ext (by have := i.isLt; have := (c default).isLt; omega)⟩
    rw [hset, Set.ncard_singleton]
    exact odd_one
  | succ d' ih =>
    rw [odd_ncard_isPanchromatic_iff (Nat.succ_pos d')
      (isWeakPseudomanifold_kuhnComplex (d' + 1) N) (finite_faces_kuhnComplex (d' + 1) N) c]
    -- Every boundary Sperner door lies in the top-weight-zero hyperplane!
    have htop_only : ∀ ρ : Finset (CumulativeGridPoint (d' + 1) N),
        (kuhnComplex (d' + 1) N).IsBoundaryRidge (d' + 1) ρ → IsSpernerDoor (d' + 1) c ρ →
          ∀ z ∈ ρ, kuhnBarycentricWeight (d' + 1) N z.val (Fin.last (d' + 1)) = 0 := by
      intro ρ hb hdoor
      obtain ⟨i, hi⟩ := exists_weight_eq_zero_of_isBoundaryRidge_kuhnComplex hb
      by_cases hilast : i = Fin.last (d' + 1)
      · exact hilast ▸ hi
      · exfalso
        have himem : i ∈ c '' (ρ : Set _) := by
          rw [hdoor.2]; exact ⟨Set.mem_univ i, hilast⟩
        obtain ⟨z, hzρ, hcz⟩ := himem
        exact isSpernerColoring_iff_ne_of_weight_eq_zero.mp hc z i (hi z hzρ) hcz
    -- Biject boundary Sperner doors of K_{d'+1, N} with panchromatic d'-simplices of K_{d', N}!
    let eBdry : {σ' : Finset (CumulativeGridPoint d' N) |
        σ' ∈ kuhnComplex d' N ∧ IsPanchromatic d' (spernerRestrictTop hc) σ'} ≃
      {ρ : Finset (CumulativeGridPoint (d' + 1) N) |
        (kuhnComplex (d' + 1) N).IsBoundaryRidge (d' + 1) ρ ∧ IsSpernerDoor (d' + 1) c ρ} :=
      { toFun := fun σ' ↦
          let img := kuhnTopBoundaryEquiv hN ⟨σ'.val, σ'.property.1, σ'.property.2.1⟩
          ⟨img.val, img.property.1, (isSpernerDoor_image_snoc_iff hc).mpr σ'.property.2⟩
        invFun := fun ρ ↦
          let pre := (kuhnTopBoundaryEquiv hN).symm ⟨ρ.val, ρ.property.1, htop_only ρ.val
              ρ.property.1 ρ.property.2⟩
          ⟨pre.val, pre.property.1, (isSpernerDoor_image_snoc_iff hc).mp (by
            have himg := congrArg Subtype.val
              ((kuhnTopBoundaryEquiv hN).apply_symm_apply ⟨ρ.val, ρ.property.1, htop_only ρ.val
                  ρ.property.1 ρ.property.2⟩)
            dsimp only [coe_kuhnTopBoundaryEquiv_apply] at himg
            rw [himg]; exact ρ.property.2)⟩
        left_inv := fun σ' ↦ Subtype.ext (by
          have h := congrArg Subtype.val
            ((kuhnTopBoundaryEquiv hN).symm_apply_apply ⟨σ'.val, σ'.property.1, σ'.property.2.1⟩)
          dsimp only [coe_kuhnTopBoundaryEquiv_symm_apply, coe_kuhnTopBoundaryEquiv_apply] at h ⊢
          exact h)
        right_inv := fun ρ ↦ Subtype.ext (by
          have h := congrArg Subtype.val
            ((kuhnTopBoundaryEquiv hN).apply_symm_apply
              ⟨ρ.val, ρ.property.1, htop_only ρ.val ρ.property.1 ρ.property.2⟩)
          dsimp only [coe_kuhnTopBoundaryEquiv_apply, coe_kuhnTopBoundaryEquiv_symm_apply] at h ⊢
          exact h) }
    have hncard : Set.ncard {ρ : Finset (CumulativeGridPoint (d' + 1) N) |
        (kuhnComplex (d' + 1) N).IsBoundaryRidge (d' + 1) ρ ∧ IsSpernerDoor (d' + 1) c ρ} =
      Set.ncard {σ' : Finset (CumulativeGridPoint d' N) |
        σ' ∈ kuhnComplex d' N ∧ IsPanchromatic d' (spernerRestrictTop hc) σ'} := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr eBdry.symm
    rw [hncard]
    exact ih (isSpernerColoring_spernerRestrictTop hc)

/-- Existence form of Sperner's lemma: for every $d \in \mathbb{N}$, every $1 \le N$, and every
Sperner coloring $c : V_{d, N} \to \mathrm{Fin}(d + 1)$, the Freudenthal–Kuhn complex
$\mathcal{K}_{d, N}$ contains at least one $c$-panchromatic $d$-simplex. -/
theorem exists_isPanchromatic_kuhnComplex {d N : ℕ} (hN : 1 ≤ N)
    {c : CumulativeGridPoint d N → Fin (d + 1)} (hc : IsSpernerColoring d N c) :
    ∃ σ ∈ kuhnComplex d N, IsPanchromatic d c σ := by
  have hodd := odd_ncard_isPanchromatic_kuhnComplex hN hc
  obtain ⟨σ, hσK, hp⟩ := Set.nonempty_of_ncard_ne_zero (fun h0 ↦ Nat.not_odd_zero (h0 ▸ hodd))
  exact ⟨σ, hσK, hp⟩

end PreAbstractSimplicialComplex

/-- **Closed Sperner cover intersection theorem on $\Delta^d$** (ambient coordinate form): if
$A_0, \dots, A_d \subseteq \Delta^d$ are closed subsets of the standard geometric $d$-simplex
$\Delta^d = \{x : \mathrm{Fin}(d + 1) \to \mathbb{R} \mid (\forall i, 0 \le x_i) \wedge \sum_i x_i =
1\}$ such that every $x \in \Delta^d$ belongs to $A_i$ for some index $i$ with $x_i > 0$, then
$\bigcap_{i = 0}^{d} A_i$ is nonempty (and contained in $\Delta^d$). -/
theorem nonempty_iInter_of_isClosed_sperner_cover {d : ℕ}
    (A : Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hsub : ∀ i, A i ⊆ Set.range fun t : Convexity.StdSimplex ℝ (Fin (d + 1)) ↦ ⇑t.weights)
    (hclosed : ∀ i, IsClosed (A i))
    (hcover : ∀ x ∈ (Set.range fun t : Convexity.StdSimplex ℝ (Fin (d + 1)) ↦ ⇑t.weights),
      ∃ i : Fin (d + 1), 0 < x i ∧ x ∈ A i) :
    (⋂ i : Fin (d + 1), A i).Nonempty := by
  classical
  -- For each m : ℕ, apply Sperner's lemma at resolution N = m + 1 ≥ 1!
  have hex_seq : ∀ m : ℕ, ∃ u : Fin (d + 1) → CumulativeGridPoint d (m + 1),
      (∀ i, kuhnToSimplex (u i) ∈ A i) ∧
        ∀ i j, |kuhnToSimplex (u i) j - kuhnToSimplex (u 0) j| ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    have hN : 1 ≤ m + 1 := Nat.succ_pos m
    have hpoint : ∀ z : CumulativeGridPoint d (m + 1),
        ∃ i : Fin (d + 1), 0 < kuhnBarycentricWeight d (m + 1) z.val i ∧ kuhnToSimplex z ∈ A i := by
      intro z
      obtain ⟨i, hpos_real, hzA⟩ := hcover (kuhnToSimplex z) (kuhnToSimplex_mem_range_weights hN z)
      rw [kuhnToSimplex_apply, div_pos_iff_of_pos_right (by positivity)] at hpos_real
      exact ⟨i, by exact_mod_cast hpos_real, hzA⟩
    choose c hc_pos hc_mem using hpoint
    obtain ⟨σ, hσK, hp⟩ := PreAbstractSimplicialComplex.exists_isPanchromatic_kuhnComplex hN hc_pos
    obtain ⟨b, π, hgrid, rfl⟩ :=
      PreAbstractSimplicialComplex.mem_kuhnComplex_and_card_eq_iff.mp ⟨hσK, hp.1⟩
    have hcolor : ∀ i : Fin (d + 1), ∃ k : Fin (d + 1), c (gridKuhnVertex hgrid k) = i := fun i ↦ by
      obtain ⟨z, hz, hcz⟩ := hp.exists_mem_color_eq i
      obtain ⟨k, rfl⟩ := mem_gridKuhnSimplexFinset_iff.mp hz
      exact ⟨k, hcz⟩
    choose κ hκ using hcolor
    refine ⟨fun i ↦ gridKuhnVertex hgrid (κ i), fun i ↦ ?_, fun i j ↦ ?_⟩
    · have hm := hc_mem (gridKuhnVertex hgrid (κ i)); rwa [hκ i] at hm
    · simpa [Nat.cast_add, Nat.cast_one] using
      abs_kuhnToSimplex_gridKuhnVertex_sub_le hN hgrid (κ i) (κ 0) j
  choose u hu_A hu_mesh using hex_seq
  have hcomp : IsCompact (Set.range fun t : Convexity.StdSimplex ℝ (Fin (d + 1)) ↦ ⇑t.weights) :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (d + 1))).continuous
  obtain ⟨x_star, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (fun m ↦ hsub 0 (hu_A m 0))
  refine ⟨x_star, Set.mem_iInter.mpr fun i ↦ ?_⟩
  have hlim_i : Filter.Tendsto (fun m ↦ kuhnToSimplex (u (φ m) i)) Filter.atTop (nhds x_star) := by
    rw [tendsto_pi_nhds] at hφ_lim ⊢
    intro j
    have hdiff : Filter.Tendsto
        (fun m ↦ kuhnToSimplex (u (φ m) i) j - kuhnToSimplex (u (φ m) 0) j)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) (fun m ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Real.norm_eq_abs]
      exact (hu_mesh (φ m) i j).trans (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le m) 1))
    simpa using hdiff.add (hφ_lim j)
  exact (hclosed i).mem_of_tendsto hlim_i (Filter.Eventually.of_forall fun m ↦ hu_A (φ m) i)

namespace Convexity.StdSimplex

/-- **Closed Sperner cover intersection theorem on `Convexity.StdSimplex ℝ (Fin (d + 1))`**: if
$A_0, \dots, A_d$ are closed subsets of `Convexity.StdSimplex ℝ (Fin (d + 1))` such that every
point $t \in \Delta^d$ belongs to $A_i$ for some index $i$ with $t.\mathrm{weights}(i) > 0$, then
$\bigcap_{i = 0}^{d} A_i$ is nonempty. -/
theorem nonempty_iInter_of_isClosed_sperner_cover {d : ℕ}
    (A : Fin (d + 1) → Set (Convexity.StdSimplex ℝ (Fin (d + 1))))
    (hclosed : ∀ i, IsClosed (A i))
    (hcover : ∀ t : Convexity.StdSimplex ℝ (Fin (d + 1)),
      ∃ i : Fin (d + 1), 0 < t.weights i ∧ t ∈ A i) :
    (⋂ i : Fin (d + 1), A i).Nonempty := by
  let emb : Convexity.StdSimplex ℝ (Fin (d + 1)) → (Fin (d + 1) → ℝ) := fun t ↦ ⇑t.weights
  have hemb : Topology.IsEmbedding emb := isEmbedding_toFun_comp_weights ℝ (Fin (d + 1))
  have hne := _root_.nonempty_iInter_of_isClosed_sperner_cover (fun i ↦ emb '' A i)
    (fun i ↦ Set.image_subset_range emb (A i))
    (fun i ↦ ((hclosed i).isCompact.image hemb.continuous).isClosed)
    (by
      rintro _ ⟨t, rfl⟩
      obtain ⟨i, hpos, htA⟩ := hcover t
      exact ⟨i, hpos, ⟨t, htA, rfl⟩⟩)
  obtain ⟨y, hy⟩ := hne
  obtain ⟨t, rfl⟩ : y ∈ Set.range emb :=
    Set.image_subset_range emb (A 0) (Set.mem_iInter.mp hy 0)
  refine ⟨t, Set.mem_iInter.mpr fun i ↦ ?_⟩
  obtain ⟨s, hsA, hst⟩ := Set.mem_iInter.mp hy i
  exact hemb.injective hst ▸ hsA

end Convexity.StdSimplex

end SpernersLemmaAndClosedCover

section Witnesses

/-- Canonical minimal-positive-weight Sperner coloring $c(z) = \min\{i \mid w_N(z)(i) > 0\}$ on
$V_{d, N}$ for $1 \le N$. -/
def minPosColoring {d N : ℕ} (hN : 1 ≤ N) (z : CumulativeGridPoint d N) : Fin (d + 1) :=
  Fin.find (fun i : Fin (d + 1) ↦ 0 < kuhnBarycentricWeight d N z.val i)
    (by
      by_contra hall; push Not at hall
      have hzero : ∀ i : Fin (d + 1), kuhnBarycentricWeight d N z.val i = 0 := fun i ↦
        le_antisymm (hall i) (kuhnBarycentricWeight_nonneg z i)
      have hsum := sum_kuhnBarycentricWeight d N z.val
      simp only [hzero, Finset.sum_const_zero] at hsum; omega)

/-- For every $d \in \mathbb{N}$ and $1 \le N$, `minPosColoring hN` is a Sperner coloring. -/
theorem isSpernerColoring_minPosColoring {d N : ℕ} (hN : 1 ≤ N) :
    IsSpernerColoring d N (minPosColoring hN) :=
  fun z ↦ Fin.find_spec (p := fun i : Fin (d + 1) ↦ 0 < kuhnBarycentricWeight d N z.val i) _

/-- Minimality of `minPosColoring`: if $0 < w_N(z)(j)$, then `minPosColoring hN z ≤ j`. -/
theorem minPosColoring_le_of_pos {d N : ℕ} (hN : 1 ≤ N) {z : CumulativeGridPoint d N}
    {j : Fin (d + 1)} (hj : 0 < kuhnBarycentricWeight d N z.val j) :
    minPosColoring hN z ≤ j :=
  (Fin.find_le_of_pos (p := fun i : Fin (d + 1) ↦ 0 < kuhnBarycentricWeight d N z.val i) _) hj

/-- Concrete witness on $V_{1, 2}$: `minPosColoring` has a unique panchromatic $1$-simplex in
$\mathcal{K}_{1, 2}$ (count equal to $1$). -/
theorem ncard_isPanchromatic_minPosColoring_one_two :
    Set.ncard {σ : Finset (CumulativeGridPoint 1 2) |
      σ ∈ PreAbstractSimplicialComplex.kuhnComplex 1 2 ∧
        IsPanchromatic 1 (minPosColoring (Nat.le_succ 1)) σ} = 1 := by
  let hN : 1 ≤ 2 := Nat.le_succ 1
  let c := minPosColoring (d := 1) (N := 2) hN
  have hb0 : IsGridKuhnSimplex 1 2 0 1 := fun k ↦
    ⟨fun r₁ r₂ _ ↦ by rw [Subsingleton.elim r₁ r₂],
     fun _ ↦ by simp only [kuhnVertex_apply, Pi.zero_apply, zero_add]; split_ifs <;> omega⟩
  suffices hset : {σ : Finset (CumulativeGridPoint 1 2) |
      σ ∈ PreAbstractSimplicialComplex.kuhnComplex 1 2 ∧ IsPanchromatic 1 c σ} =
      {gridKuhnSimplexFinset hb0} by
    rw [hset, Set.ncard_singleton]
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hσK, hp⟩
    obtain ⟨b, π, hgrid, rfl⟩ :=
      PreAbstractSimplicialComplex.mem_kuhnComplex_and_card_eq_iff.mp ⟨hσK, hp.1⟩
    have hπ : π = 1 := Subsingleton.elim π 1
    subst hπ
    have hb_lo := ((hgrid 0).2 0).1
    have hb_hi := ((hgrid (Fin.last 1)).2 0).2
    simp only [kuhnVertex_zero, kuhnVertex_last] at hb_lo hb_hi
    rcases (by omega : b 0 = 0 ∨ b 0 = 1) with hb_eq0 | hb_eq1
    · have hb_fun : b = 0 := funext fun r ↦ Subsingleton.elim r 0 ▸ hb_eq0
      subst hb_fun; rfl
    · exfalso
      obtain ⟨z, hz, hcz⟩ := hp.exists_mem_color_eq 1
      obtain ⟨k, rfl⟩ := mem_gridKuhnSimplexFinset_iff.mp hz
      have hw0 : 0 < kuhnBarycentricWeight 1 2 (gridKuhnVertex hgrid k).val 0 := by
        rw [kuhnBarycentricWeight_succ_zero, coe_gridKuhnVertex, kuhnVertex_apply, hb_eq1]
        split_ifs <;> omega
      have hle : c (gridKuhnVertex hgrid k) ≤ 0 := minPosColoring_le_of_pos hN hw0
      rw [hcz] at hle
      exact absurd hle (by decide)
  · rintro rfl
    refine ⟨PreAbstractSimplicialComplex.gridKuhnSimplexFinset_mem_kuhnComplex hb0,
      card_gridKuhnSimplexFinset hb0, ?_⟩
    have hc0 : c (gridKuhnVertex hb0 0) = 1 := by
      have hw0 : kuhnBarycentricWeight 1 2 (gridKuhnVertex hb0 0).val 0 = 0 := by
        rw [kuhnBarycentricWeight_succ_zero, coe_gridKuhnVertex, kuhnVertex_zero]; rfl
      have hne0 : c (gridKuhnVertex hb0 0) ≠ 0 :=
        isSpernerColoring_iff_ne_of_weight_eq_zero.mp (isSpernerColoring_minPosColoring hN) _ 0 hw0
      have hlt := (c (gridKuhnVertex hb0 0)).isLt
      have hne_val : (c (gridKuhnVertex hb0 0) : ℕ) ≠ 0 := Fin.val_ne_zero_iff.mpr hne0
      exact Fin.ext (show (c (gridKuhnVertex hb0 0) : ℕ) = 1 by omega)
    have hc1 : c (gridKuhnVertex hb0 1) = 0 := by
      have hw1 : 0 < kuhnBarycentricWeight 1 2 (gridKuhnVertex hb0 1).val 0 := by
        rw [kuhnBarycentricWeight_succ_zero, coe_gridKuhnVertex, kuhnVertex_apply]
        simp
      exact le_antisymm (minPosColoring_le_of_pos hN hw1) (Fin.zero_le _)
    refine Set.Subset.antisymm (Set.subset_univ _) fun y _ ↦ ?_
    have hy_lt := y.isLt
    rcases (by omega : (y : ℕ) = 0 ∨ (y : ℕ) = 1) with hy | hy
    · exact ⟨gridKuhnVertex hb0 1, mem_gridKuhnSimplexFinset_iff.mpr ⟨1, rfl⟩,
        hc1.trans (Fin.ext hy.symm)⟩
    · exact ⟨gridKuhnVertex hb0 0, mem_gridKuhnSimplexFinset_iff.mpr ⟨0, rfl⟩,
        hc0.trans (Fin.ext hy.symm)⟩

/-- On $V_{1, 2}$, the constant coloring `fun _ ↦ 0` is not a Sperner coloring (violating the
Sperner condition at $z = (0)$ where $w_2(z) = (0, 2)$). -/
theorem not_isSpernerColoring_const_zero_one_two :
    ¬ IsSpernerColoring 1 2 (fun _ ↦ 0) := by
  intro hc
  have hz := hc ⟨0, isCumulativeGridPoint_zero 1 2⟩
  rw [kuhnBarycentricWeight_succ_zero] at hz
  exact lt_irrefl (0 : ℤ) hz

/-- Under the non-Sperner constant coloring `fun _ ↦ 0` on $V_{1, 2}$, $\mathcal{K}_{1, 2}$ has zero
panchromatic $1$-simplices. -/
theorem ncard_isPanchromatic_const_zero_one_two :
    Set.ncard {σ : Finset (CumulativeGridPoint 1 2) |
      σ ∈ PreAbstractSimplicialComplex.kuhnComplex 1 2 ∧
        IsPanchromatic 1 (fun _ ↦ 0) σ} = 0 := by
  have hemp : {σ : Finset (CumulativeGridPoint 1 2) |
      σ ∈ PreAbstractSimplicialComplex.kuhnComplex 1 2 ∧
        IsPanchromatic 1 (fun _ ↦ 0) σ} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun σ ⟨_, hp⟩ ↦ ?_
    obtain ⟨_, _, h1⟩ := hp.exists_mem_color_eq 1
    exact absurd h1 (by decide)
  rw [hemp, Set.ncard_empty]

/-- Positive non-vacuity witness for `IsSpernerColoring` on nontrivial grids. -/
theorem exists_isSpernerColoring (d N : ℕ) :
    ∃ c : CumulativeGridPoint (d + 1) (N + 1) → Fin (d + 2),
      IsSpernerColoring (d + 1) (N + 1) c :=
  ⟨minPosColoring (Nat.succ_pos N), isSpernerColoring_minPosColoring (Nat.succ_pos N)⟩

/-- Negative non-tautology witness for `IsSpernerColoring` on nontrivial grids. -/
theorem exists_not_isSpernerColoring (d N : ℕ) :
    ∃ c : CumulativeGridPoint (d + 1) (N + 1) → Fin (d + 2),
      ¬ IsSpernerColoring (d + 1) (N + 1) c :=
  ⟨fun _ ↦ 0, fun hc ↦ by
    have hz := hc ⟨0, isCumulativeGridPoint_zero (d + 1) (N + 1)⟩
    rw [kuhnBarycentricWeight_succ_zero] at hz
    exact lt_irrefl (0 : ℤ) hz⟩

/-- Positive non-vacuity witness for `IsPanchromatic` on `Fin (d + 2)` ($d \ge 0$, nontrivial). -/
theorem exists_isPanchromatic (d : ℕ) :
    ∃ σ : Finset (Fin (d + 2)), IsPanchromatic (d + 1) id σ :=
  ⟨Finset.univ, by simp⟩

/-- Negative non-tautology witness for `IsPanchromatic` on `Fin (d + 2)` ($d \ge 0$, nontrivial). -/
theorem exists_not_isPanchromatic (d : ℕ) :
    ∃ σ : Finset (Fin (d + 2)), ¬ IsPanchromatic (d + 1) id σ :=
  ⟨∅, fun h ↦ by simp at h⟩

/-- Positive non-vacuity witness for `IsSpernerDoor` on `Fin (d + 2)` ($d \ge 0$, nontrivial). -/
theorem exists_isSpernerDoor (d : ℕ) :
    ∃ ρ : Finset (Fin (d + 2)), IsSpernerDoor (d + 1) id ρ :=
  ⟨Finset.univ.erase (Fin.last (d + 1)), by simp [Finset.coe_erase]⟩

/-- Negative non-tautology witness for `IsSpernerDoor` on `Fin (d + 2)` ($d \ge 0$, nontrivial). -/
theorem exists_not_isSpernerDoor (d : ℕ) :
    ∃ ρ : Finset (Fin (d + 2)), ¬ IsSpernerDoor (d + 1) id ρ :=
  ⟨Finset.univ, fun h ↦ by have hc := h.1; simp at hc⟩

end Witnesses

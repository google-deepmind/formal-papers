/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.DedekindDomain.AlmostDedekind

import TauCeti.RingTheory.DedekindDomain.Overring

/-!
# Intersection Overrings, the Transfinite SP-Derived Sequence, and SP-Rank

This module develops local and intersection overrings $T_S = \bigcap_{M \in S} D_M \subseteq
\mathrm{Frac}(D)$ of an integral domain $D$, integral closedness of intersection overrings over
Dedekind domains, transfinite critical, $n$-critical, and $\omega$-critical derived sequences
$\mathrm{Crit}^\alpha(D)$, ${}^n\mathrm{Crit}^\alpha(D)$, and ${}^\omega\mathrm{Crit}^\alpha(D)$
with their associated intersection overring chains, Hartogs stabilization, inheritance of the
almost Dedekind property, and SP-rank. All proofs rely only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `Ideal.localOverring`, `Ideal.interOverring`, `Ideal.toInterOverring`: local overrings
  $D_M \subseteq \mathrm{Frac}(D)$, intersection overrings $T_S = \bigcap_{M \in S} D_M$, and the
  canonical injective ring homomorphism $D \to T_S$.
- `Ideal.equivInterOverringOfEq`, `Ideal.equivInterOverringMaxSpectrum`,
  `Ideal.localizationAtPrimeEquivInterOverring`, `Ideal.equivMaxSpectrumInterOverring`: canonical
  isomorphisms $D \simeq T_{\mathrm{Max}(D)}$, $D_M \simeq (T_S)_{M T_S}$, and maximal spectrum
  bijections $S \simeq \mathrm{Max}(T_S)$.
- `Ideal.transfiniteFilterIter`, `Ideal.transfiniteOverring`, `Ideal.nCritIter`,
  `Ideal.nSpOverring`, `Ideal.omegaCritIter`, `Ideal.omegaSpOverring`, `Ideal.critIter`,
  `Ideal.spOverring`: transfinite derived critical chains and SP-derived overring sequences.
- `HasSPRank`, `spRank`: SP-rank predicate and ordinal-valued SP-rank invariant.

## Main results

- `Ideal.interOverring_eq_top_iff`, `Ideal.interOverring_maxSpectrum_eq_range`: characterization
  of $T_S = \mathrm{Frac}(D)$ and $T_{\mathrm{Max}(D)} \simeq D$.
- `IsDedekindDomain.isIntegrallyClosed_interOverring`: integral closedness of intersection
  overrings of Dedekind domains.
- `Ideal.comap_toInterOverring_map_eq_self`, `Ideal.localRingHom_toInterOverring_bijective`,
  `Ideal.maxSpectrum_interOverring_eq_image`: contraction-extension identities, local ring
  isomorphisms, and maximal spectrum transfer.
- `IsAlmostDedekindDomain.interOverring`, `IsAlmostDedekindDomain.spOverring`: inheritance of the
  almost Dedekind property by intersection and SP-derived overrings.
- `Ideal.exists_transfiniteFilterIter_add_one_eq`, `Ideal.exists_critIter_add_one_eq`: Hartogs
  stabilization of transfinite derived chains and overring sequences.
- `hasSPRank_zero_iff_isField`, `hasSPRank_one_of_isPrincipalIdealRing`,
  `IsSPDomain.spRank_eq_one`, `exists_nontrivial_forall_not_hasSPRank`: SP-rank characterizations
  and explicit field, PID, and non-stabilizing valuation-ring witnesses.

## References

- R. Gilmer, *Multiplicative Ideal Theory*, Queen's Papers in Pure and Applied Mathematics,
  Queen's University, 1968.
- K. A. Loper and T. G. Lucas, *Factoring ideals in almost Dedekind domains*, J. Reine Angew.
  Math. **2003** (2003), `doi:10.1515/crll.2003.105`.
- B. Rago and D. Spirito, *The ramification tree and almost Dedekind domains of prescribed
  SP-rank*, Pacific J. Math. **337** (2025), 273–295, `doi:10.2140/pjm.2025.337.273`.
- N. H. Vaughan and R. W. Yeagy, *Factoring ideals into semiprime ideals*, Canad. J. Math. **30**
  (1978), 1313–1318, `doi:10.4153/cjm-1978-108-5`.
* Gaurav Digambar Patil, *Unique decomposition of orders*, arXiv:2606.10521 (2026) (source
  licensed under CC BY 4.0).
-/

public section

section BijectiveRingHomTransfer
open Ideal
variable {D T : Type*} [CommRing D] [CommRing T] {f : D →+* T}

/-- A bijective ring homomorphism preserves and reflects nonzero maximal ideals. -/
theorem Ideal.map_mem_maxSpectrum_iff_of_bijective (hf : Function.Bijective f) {M : Ideal D} :
    map f M ∈ maxSpectrum T ↔ M ∈ maxSpectrum D := by
  simp only [mem_maxSpectrum_iff, Ideal.isMaximal_map_iff_of_bijective f hf, ne_eq,
    Ideal.map_eq_bot_iff_of_injective hf.1]

private lemma Ideal.fg_map_iff_of_bijective (hf : Function.Bijective f) {I : Ideal D} :
    (map f I).FG ↔ I.FG := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f⟩
  let e : D ≃+* T := RingEquiv.ofBijective f hf
  have h1 : (map (e.symm : T →+* D) (map f I)).FG := h.map (e.symm : T →+* D)
  rwa [(map_comap_of_equiv e.symm).trans (comap_map_of_bijective f hf)] at h1

/-- A bijective ring homomorphism preserves and reflects $n$-critical maximal ideals. -/
theorem Ideal.map_mem_nCritSpectrum_iff_of_bijective (hf : Function.Bijective f) {n : ℕ}
    {M : Ideal D} : map f M ∈ nCritSpectrum T n ↔ M ∈ nCritSpectrum D n := by
  have hval := localVal_map_of_bijective (D := D) (T := T) hf
  simp only [mem_nCritSpectrum_iff, isNCriticalMaximal_iff, map_mem_maxSpectrum_iff_of_bijective hf]
  refine and_congr_right' ⟨fun h I hFG hI0 hIM ↦ ?_, fun h J hFG hJ0 hJM ↦ ?_⟩
  · obtain ⟨N', hN', hlt⟩ := h (map f I) (hFG.map f)
      ((Ideal.map_eq_bot_iff_of_injective hf.1).not.mpr hI0) (map_mono hIM)
    rw [← map_comap_of_surjective f hf.2 N'] at hN' hlt; rw [hval] at hlt
    exact ⟨comap f N', (map_mem_maxSpectrum_iff_of_bijective hf).mp hN', hlt⟩
  · rw [← map_comap_of_surjective f hf.2 J] at hFG hJ0 hJM ⊢
    obtain ⟨N, hN, hlt⟩ := h (comap f J) ((fg_map_iff_of_bijective hf).mp hFG)
      ((Ideal.map_eq_bot_iff_of_injective hf.1).not.mp hJ0)
      ((Ideal.relIsoOfBijective f hf).symm.le_iff_le.mp hJM)
    exact ⟨map f N, (map_mem_maxSpectrum_iff_of_bijective hf).mpr hN,
      (hval N (comap f J)).symm ▸ hlt⟩

/-- A bijective ring homomorphism preserves and reflects critical maximal ideals. -/
theorem Ideal.map_mem_critSpectrum_iff_of_bijective (hf : Function.Bijective f) {M : Ideal D} :
    map f M ∈ critSpectrum T ↔ M ∈ critSpectrum D := by
  rw [← nCritSpectrum_one_eq_critSpectrum, ← nCritSpectrum_one_eq_critSpectrum]
  exact map_mem_nCritSpectrum_iff_of_bijective hf

/-- A bijective ring homomorphism preserves and reflects $\omega$-critical maximal ideals. -/
theorem Ideal.map_mem_omegaCritSpectrum_iff_of_bijective (hf : Function.Bijective f) {M : Ideal D} :
    map f M ∈ omegaCritSpectrum T ↔ M ∈ omegaCritSpectrum D := by
  simp only [omegaCritSpectrum_eq_iInter, Set.mem_iInter, map_mem_nCritSpectrum_iff_of_bijective hf]
end BijectiveRingHomTransfer

section OverringAndSPRank
open Ideal

/- Explicit universe `u` ensures `Ordinal.{u}` in `Ideal.transfiniteFilterIter` matches the
universe level of `Set (Ideal D)` for Hartogs stabilization. -/
universe u
variable (D : Type u) [CommRing D] [IsDomain D]

/-- The local overring $D_M \subseteq \mathrm{Frac}(D)$ of an integral domain $D$ at an ideal $M$,
equal to the localization subring at $M$ when $M$ is prime and $\top$ otherwise. -/
@[expose] noncomputable def Ideal.localOverring (M : Ideal D) : Subring (FractionRing D) :=
  ⨅ _ : M.IsPrime, (Localization.subalgebra.ofField (FractionRing D) M.primeCompl
    M.primeCompl_le_nonZeroDivisors).toSubring

/-- Definitional characterization of the local overring $D_M \subseteq \mathrm{Frac}(D)$. -/
lemma Ideal.localOverring_def (M : Ideal D) :
    localOverring D M = ⨅ _ : M.IsPrime,
      (Localization.subalgebra.ofField (FractionRing D) M.primeCompl
        M.primeCompl_le_nonZeroDivisors).toSubring := rfl

/-- When $M$ is a prime ideal of $D$, `Ideal.localOverring` agrees with the localization subring
of $\mathrm{Frac}(D)$ at $M$. -/
theorem Ideal.localOverring_of_isPrime {M : Ideal D} [hM : M.IsPrime] :
    localOverring D M = (Localization.subalgebra.ofField (FractionRing D) M.primeCompl
      M.primeCompl_le_nonZeroDivisors).toSubring := iInf_pos hM

/-- When $M$ is not a prime ideal of $D$, `Ideal.localOverring` equals the full fraction field
$\top$. -/
theorem Ideal.localOverring_of_not_isPrime {M : Ideal D} (hM : ¬ M.IsPrime) :
    localOverring D M = ⊤ := iInf_neg hM

/-- The local overring of $D$ at the unit ideal $\top$ equals the full fraction field $\top$. -/
@[simp, grind =] theorem Ideal.localOverring_top : localOverring D ⊤ = ⊤ :=
  localOverring_of_not_isPrime D fun h ↦ h.ne_top rfl

/-- Membership in the local overring $D_M \subseteq \mathrm{Frac}(D)$ at a prime ideal $M$ of $D$
is given by fractions $a s^{-1}$ with $a \in D$ and $s \in D \setminus M$. -/
theorem Ideal.mem_localOverring_iff_of_isPrime {M : Ideal D} [M.IsPrime] {x : FractionRing D} :
    x ∈ localOverring D M ↔ ∃ a : D, ∃ s ∉ M,
      x = algebraMap D (FractionRing D) a * (algebraMap D (FractionRing D) s)⁻¹ := by
  rw [localOverring_of_isPrime]
  exact ⟨fun ⟨a, s, hs, hx⟩ ↦ ⟨a, s, hs, hx⟩, fun ⟨a, s, hs, hx⟩ ↦ ⟨a, s, hs, hx⟩⟩

/-- The intersection overring $T_S = \bigcap_{M \in S} D_M \subseteq \mathrm{Frac}(D)$ associated
to a set $S$ of ideals of $D$. -/
@[expose] noncomputable def Ideal.interOverring (S : Set (Ideal D)) : Subring (FractionRing D) :=
  ⨅ M ∈ S, localOverring D M

/-- Definitional characterization of the intersection overring $T_S \subseteq \mathrm{Frac}(D)$. -/
lemma Ideal.interOverring_def (S : Set (Ideal D)) :
    interOverring D S = ⨅ M ∈ S, localOverring D M := rfl

/-- An element of $\mathrm{Frac}(D)$ belongs to $T_S$ if and only if it belongs to $D_M$ for every
$M \in S$. -/
@[simp, grind =] theorem Ideal.mem_interOverring_iff {S : Set (Ideal D)} {x : FractionRing D} :
    x ∈ interOverring D S ↔ ∀ M ∈ S, x ∈ localOverring D M := by
  simp only [interOverring_def, Subring.mem_iInf]

/-- The intersection overring over the empty set of ideals is the full fraction field $\top$. -/
@[simp, grind =] theorem Ideal.interOverring_empty : interOverring D ∅ = ⊤ := by
  simp [interOverring_def]

/-- The intersection overring over a singleton $\{M\}$ equals the local overring $D_M$. -/
@[simp, grind =] theorem Ideal.interOverring_singleton (M : Ideal D) :
    interOverring D {M} = localOverring D M := by simp [interOverring_def]

/-- The intersection overring operator $S \mapsto T_S$ reverses inclusions of ideal sets. -/
theorem Ideal.interOverring_anti {S₁ S₂ : Set (Ideal D)} (h : S₁ ⊆ S₂) :
    interOverring D S₂ ≤ interOverring D S₁ := biInf_mono h

/-- For $S \subseteq \mathrm{Max}(D)$, $\bigcap_{M \in S} D_M = \top$ if and only if
$S = \emptyset$. -/
theorem Ideal.interOverring_eq_top_iff {S : Set (Ideal D)} (hS : S ⊆ maxSpectrum D) :
    interOverring D S = ⊤ ↔ S = ∅ := by
  refine ⟨fun htop ↦ Set.eq_empty_iff_forall_notMem.mpr fun M hMS ↦ ?_,
    fun h ↦ h ▸ interOverring_empty D⟩
  obtain ⟨hM_max, hM_ne_bot⟩ := hS hMS; have := hM_max.isPrime
  obtain ⟨x, hxM, hx0⟩ := M.ne_bot_iff.mp hM_ne_bot
  have hmem : (algebraMap D (FractionRing D) x)⁻¹ ∈ localOverring D M :=
    (mem_interOverring_iff D).mp (htop ▸ Subring.mem_top _) M hMS
  rcases (mem_localOverring_iff_of_isPrime D).mp hmem with ⟨a, s, hsM, heq⟩
  have hmap_x := (map_ne_zero_iff _ (IsFractionRing.injective D (FractionRing D))).mpr hx0
  have hmap_s : algebraMap D (FractionRing D) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective D _)).mpr fun h ↦ hsM (h ▸ M.zero_mem)
  have hmul : algebraMap D (FractionRing D) s = algebraMap D (FractionRing D) (a * x) := by
    calc algebraMap D (FractionRing D) s
        = (algebraMap D (FractionRing D) x)⁻¹ * algebraMap D (FractionRing D) x *
            algebraMap D (FractionRing D) s := by rw [inv_mul_cancel₀ hmap_x, one_mul]
      _ = algebraMap D (FractionRing D) a * (algebraMap D (FractionRing D) s)⁻¹ *
            algebraMap D (FractionRing D) s * algebraMap D (FractionRing D) x := by rw [heq]; ring
      _ = algebraMap D (FractionRing D) (a * x) := by
          rw [mul_assoc (algebraMap D (FractionRing D) a), inv_mul_cancel₀ hmap_s, mul_one, map_mul]
  exact hsM (IsFractionRing.injective D (FractionRing D) hmul ▸ M.mul_mem_left a hxM)

/-- Every element of $D$ maps into the intersection overring $T_S \subseteq \mathrm{Frac}(D)$. -/
theorem Ideal.algebraMap_mem_interOverring (S : Set (Ideal D)) (a : D) :
    algebraMap D (FractionRing D) a ∈ interOverring D S :=
  (mem_interOverring_iff D).mpr fun _ _ ↦
    Subring.mem_iInf.mpr fun hM ↦ ⟨a, 1, hM.one_notMem, by simp⟩

/-- The canonical injective ring homomorphism from $D$ into $\bigcap_{M \in S} D_M$. -/
@[expose] noncomputable def Ideal.toInterOverring (S : Set (Ideal D)) :
    D →+* ↥(interOverring D S) :=
  (algebraMap D (FractionRing D)).codRestrict (interOverring D S) (algebraMap_mem_interOverring D S)

/-- Definitional characterization of the canonical homomorphism $D \to T_S$. -/
lemma Ideal.toInterOverring_def (S : Set (Ideal D)) :
    toInterOverring D S = (algebraMap D (FractionRing D)).codRestrict (interOverring D S)
      (algebraMap_mem_interOverring D S) := rfl

/-- Coercing `Ideal.toInterOverring D S a` into $\mathrm{Frac}(D)$ gives the canonical image of
$a$ in $\mathrm{Frac}(D)$. -/
@[simp, grind =] lemma Ideal.coe_toInterOverring_apply (S : Set (Ideal D)) (a : D) :
    (toInterOverring D S a : FractionRing D) = algebraMap D (FractionRing D) a := rfl

/-- The canonical ring homomorphism $D \to T_S$ is injective for every set $S$ of ideals of $D$. -/
theorem Ideal.toInterOverring_injective (S : Set (Ideal D)) :
    Function.Injective (toInterOverring D S) :=
  fun _ _ hab ↦ IsFractionRing.injective D (FractionRing D) (congr_arg Subtype.val hab)

/-- For any integral domain $D$, $\bigcap_{M \in \mathrm{Max}(D)} D_M$ equals the canonical image
of $D$ inside $\mathrm{Frac}(D)$. -/
theorem Ideal.interOverring_maxSpectrum_eq_range :
    interOverring D (maxSpectrum D) = (algebraMap D (FractionRing D)).range := by
  refine le_antisymm (fun x hx ↦ ?_)
    (by rintro _ ⟨a, rfl⟩; exact algebraMap_mem_interOverring D _ a)
  let I : Ideal D :=
    { carrier := {s : D | ∃ a : D, x * algebraMap D (FractionRing D) s =
        algebraMap D (FractionRing D) a}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {_ _} ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ↦
        ⟨a₁ + a₂, by rw [map_add, mul_add, ha₁, ha₂, map_add]⟩
      smul_mem' := fun c _ ⟨a, ha⟩ ↦
        ⟨c * a, by rw [smul_eq_mul, map_mul, ← mul_assoc, mul_comm x, mul_assoc, ha, ← map_mul]⟩ }
  have hI_top : I = ⊤ := by
    by_contra hI_ne
    obtain ⟨M, hM_max, hIM⟩ := exists_le_maximal I hI_ne
    obtain ⟨a₀, b₀, hb₀⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors D) x
    have hb₀_mem : (b₀ : D) ∈ I := ⟨a₀, by rw [← hb₀, IsLocalization.mk'_spec]⟩
    have hb₀_ne : (b₀ : D) ≠ 0 := nonZeroDivisors.ne_zero b₀.property
    have hM_ne_bot : M ≠ ⊥ := fun hbot ↦ hb₀_ne (mem_bot.mp (hbot ▸ hIM hb₀_mem))
    have : M.IsPrime := hM_max.isPrime
    have hxM : x ∈ localOverring D M := (mem_interOverring_iff D).mp hx M ⟨hM_max, hM_ne_bot⟩
    rcases (mem_localOverring_iff_of_isPrime D).mp hxM with ⟨c, s, hsM, hxs⟩
    have hmap_s : algebraMap D (FractionRing D) s ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective D _)).mpr fun h ↦ hsM (h ▸ M.zero_mem)
    exact hsM (hIM ⟨c, by rw [hxs, mul_assoc, inv_mul_cancel₀ hmap_s, mul_one]⟩)
  rcases (hI_top ▸ Submodule.mem_top : (1 : D) ∈ I) with ⟨a, ha⟩
  exact ⟨a, by simpa using ha.symm⟩

/-- When $S = \mathrm{Max}(D)$, the canonical ring homomorphism $D \to T_S$ is bijective. -/
theorem Ideal.toInterOverring_bijective_of_eq {S : Set (Ideal D)} (hS : S = maxSpectrum D) :
    Function.Bijective (toInterOverring D S) :=
  ⟨toInterOverring_injective D S, by
    rintro ⟨x, hx⟩; rw [hS, interOverring_maxSpectrum_eq_range D] at hx
    rcases hx with ⟨a, rfl⟩; exact ⟨a, rfl⟩⟩

/-- The canonical ring isomorphism $D \simeq \bigcap_{M \in S} D_M$ when $S = \mathrm{Max}(D)$. -/
@[expose] noncomputable def Ideal.equivInterOverringOfEq {S : Set (Ideal D)}
    (hS : S = maxSpectrum D) : D ≃+* ↥(interOverring D S) :=
  RingEquiv.ofBijective (toInterOverring D S) (toInterOverring_bijective_of_eq D hS)

/-- Definitional characterization of `Ideal.equivInterOverringOfEq`. -/
lemma Ideal.equivInterOverringOfEq_def {S : Set (Ideal D)} (hS : S = maxSpectrum D) :
    equivInterOverringOfEq D hS =
      RingEquiv.ofBijective (toInterOverring D S) (toInterOverring_bijective_of_eq D hS) := rfl

/-- Evaluating `Ideal.equivInterOverringOfEq` on $a \in D$ gives `Ideal.toInterOverring D S a`. -/
@[simp, grind =] lemma Ideal.equivInterOverringOfEq_apply {S : Set (Ideal D)}
    (hS : S = maxSpectrum D) (a : D) : equivInterOverringOfEq D hS a = toInterOverring D S a := rfl

/-- The inverse of `Ideal.equivInterOverringOfEq` sends `Ideal.toInterOverring D S a` back to
$a$. -/
@[simp, grind =] lemma Ideal.equivInterOverringOfEq_symm_toInterOverring {S : Set (Ideal D)}
    (hS : S = maxSpectrum D) (a : D) :
    (equivInterOverringOfEq D hS).symm (toInterOverring D S a) = a :=
  (equivInterOverringOfEq D hS).symm_apply_apply a

/-- The canonical ring isomorphism $D \simeq \bigcap_{M \in \mathrm{Max}(D)} D_M$. -/
@[expose] noncomputable def Ideal.equivInterOverringMaxSpectrum :
    D ≃+* ↥(interOverring D (maxSpectrum D)) := equivInterOverringOfEq D rfl

/-- Definitional characterization of `Ideal.equivInterOverringMaxSpectrum`. -/
lemma Ideal.equivInterOverringMaxSpectrum_def :
    equivInterOverringMaxSpectrum D = equivInterOverringOfEq D rfl := rfl

/-- Evaluating `Ideal.equivInterOverringMaxSpectrum` on $a \in D$ gives the image of $a$ in
$T_{\mathrm{Max}(D)}$. -/
@[simp, grind =] lemma Ideal.equivInterOverringMaxSpectrum_apply (a : D) :
    equivInterOverringMaxSpectrum D a = toInterOverring D (maxSpectrum D) a := rfl

/-- The inverse of `Ideal.equivInterOverringMaxSpectrum` sends the image of $a \in D$ in
$T_{\mathrm{Max}(D)}$ back to $a$. -/
@[simp, grind =] lemma Ideal.equivInterOverringMaxSpectrum_symm_toInterOverring (a : D) :
    (equivInterOverringMaxSpectrum D).symm (toInterOverring D (maxSpectrum D) a) = a :=
  (equivInterOverringMaxSpectrum D).symm_apply_apply a

/-- The transfinite derived spectrum sequence $\mathcal{F}^\alpha(D)$ of a spectrum selector
$\mathcal{F}$ along ordinals $\alpha$. -/
@[expose] noncomputable def Ideal.transfiniteFilterIter
    (F : ∀ (R : Type u) [CommRing R] [IsDomain R], Set (Ideal R)) (α : Ordinal.{u}) :
    Set (Ideal D) :=
  Ordinal.limitRecOn α (maxSpectrum D)
    (fun _ S ↦ {P : Ideal D | P ∈ S ∧ map (toInterOverring D S) P ∈ F ↥(interOverring D S)})
    (fun o _ ih ↦ ⋂ β : Set.Iio o, ih β.val β.property)

/-- Definitional characterization of the transfinite derived spectrum sequence
$\mathcal{F}^\alpha(D)$. -/
lemma Ideal.transfiniteFilterIter_def
    (F : ∀ (R : Type u) [CommRing R] [IsDomain R], Set (Ideal R)) (α : Ordinal.{u}) :
    transfiniteFilterIter D F α = Ordinal.limitRecOn α (maxSpectrum D)
      (fun _ S ↦ {P : Ideal D | P ∈ S ∧ map (toInterOverring D S) P ∈ F ↥(interOverring D S)})
      (fun o _ ih ↦ ⋂ β : Set.Iio o, ih β.val β.property) := rfl

/-- The transfinite intersection overring sequence $T_\alpha^{\mathcal{F}}(D)$ associated to a
spectrum selector $\mathcal{F}$. -/
noncomputable abbrev Ideal.transfiniteOverring
    (F : ∀ (R : Type u) [CommRing R] [IsDomain R], Set (Ideal R)) (α : Ordinal.{u}) :
    Subring (FractionRing D) :=
  interOverring D (transfiniteFilterIter D F α)

/-- At stage $0$, the transfinite derived sequence $\mathcal{F}^0(D)$ equals $\mathrm{Max}(D)$. -/
@[simp, grind =] lemma Ideal.transfiniteFilterIter_zero
    (F : ∀ (R : Type u) [CommRing R] [IsDomain R], Set (Ideal R)) :
    transfiniteFilterIter D F 0 = maxSpectrum D := Ordinal.limitRecOn_zero _ _ _

/-- Successor-step formula for the transfinite derived sequence $\mathcal{F}^{\beta+1}(D)$. -/
@[grind =] lemma Ideal.transfiniteFilterIter_add_one
    (F : ∀ (R : Type u) [CommRing R] [IsDomain R], Set (Ideal R)) (β : Ordinal.{u}) :
    transfiniteFilterIter D F (β + 1) =
      {P : Ideal D | P ∈ transfiniteFilterIter D F β ∧
        map (toInterOverring D (transfiniteFilterIter D F β)) P ∈
          F ↥(transfiniteOverring D F β)} := by
  rw [transfiniteFilterIter, Ordinal.limitRecOn_add_one]; rfl

/-- At a limit ordinal $\alpha$, $\mathcal{F}^\alpha(D) = \bigcap_{\beta < \alpha}
\mathcal{F}^\beta(D)$. -/
theorem Ideal.transfiniteFilterIter_of_isSuccLimit
    (F : ∀ (R : Type u) [CommRing R] [IsDomain R], Set (Ideal R)) {α : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) :
    transfiniteFilterIter D F α = ⋂ β : Set.Iio α, transfiniteFilterIter D F β.val := by
  rw [transfiniteFilterIter, Ordinal.limitRecOn_limit _ _ _ _ hα]; rfl

/-- The transfinite derived sequence $\mathcal{F}^\alpha(D)$ is antitone in $\alpha$. -/
theorem Ideal.transfiniteFilterIter_antitone
    (F : ∀ (R : Type u) [CommRing R] [IsDomain R], Set (Ideal R)) :
    Antitone (transfiniteFilterIter D F) := by
  intro β o hle
  induction o using Ordinal.limitRecOn with
  | zero => obtain rfl : β = 0 := nonpos_iff_eq_zero.mp hle; exact Set.Subset.rfl
  | add_one γ ih =>
    rcases Order.le_succ_iff_eq_or_le.mp hle with rfl | hβγ
    · exact Set.Subset.rfl
    · intro P hP; rw [transfiniteFilterIter_add_one] at hP; exact ih hβγ hP.1
  | limit o ho _ =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Set.Subset.rfl
    · rw [transfiniteFilterIter_of_isSuccLimit D F ho]
      exact Set.iInter_subset (fun γ : Set.Iio o ↦ transfiniteFilterIter D F γ.val) ⟨β, hlt⟩

/-- The transfinite overring sequence $T_\alpha^{\mathcal{F}}(D)$ is monotone in $\alpha$. -/
theorem Ideal.transfiniteOverring_mono
    (F : ∀ (R : Type u) [CommRing R] [IsDomain R], Set (Ideal R)) :
    Monotone (transfiniteOverring D F) :=
  fun _ _ hle ↦ interOverring_anti D (transfiniteFilterIter_antitone D F hle)

private lemma Ideal.transfiniteFilterIter_one_eq
    (F : ∀ (R : Type u) [CommRing R] [IsDomain R], Set (Ideal R))
    (h_sub : F D ⊆ maxSpectrum D)
    (h_bij : ∀ {T : Type u} [CommRing T] [IsDomain T] {f : D →+* T},
      Function.Bijective f → ∀ {M : Ideal D}, map f M ∈ F T ↔ M ∈ F D) :
    transfiniteFilterIter D F 1 = F D := by
  have h10 : (1 : Ordinal.{u}) = 0 + 1 := (zero_add 1).symm
  rw [h10, transfiniteFilterIter_add_one]; ext P
  rw [Set.mem_ofPred_eq,
    h_bij (equivInterOverringOfEq D (transfiniteFilterIter_zero D F)).bijective,
    transfiniteFilterIter_zero, and_iff_right_iff_imp]
  exact fun h ↦ h_sub h

/-- The transfinite $n$-critical derived sequence ${}^n\mathrm{Crit}^\alpha(D)$. -/
@[expose] noncomputable def Ideal.nCritIter (n : ℕ) (α : Ordinal.{u}) : Set (Ideal D) :=
  transfiniteFilterIter D (fun R _ _ ↦ nCritSpectrum R n) α

/-- Definitional characterization of the transfinite $n$-critical derived sequence
${}^n\mathrm{Crit}^\alpha(D)$. -/
lemma Ideal.nCritIter_def (n : ℕ) (α : Ordinal.{u}) :
    nCritIter D n α = transfiniteFilterIter D (fun R _ _ ↦ nCritSpectrum R n) α := rfl

/-- The transfinite $n$-SP overring sequence ${}^n T_\alpha(D)$. -/
noncomputable abbrev Ideal.nSpOverring (n : ℕ) (α : Ordinal.{u}) :
    Subring (FractionRing D) :=
  interOverring D (nCritIter D n α)

/-- At stage $0$, ${}^n\mathrm{Crit}^0(D) = \mathrm{Max}(D)$. -/
@[simp, grind =] lemma Ideal.nCritIter_zero (n : ℕ) : nCritIter D n 0 = maxSpectrum D :=
  transfiniteFilterIter_zero D _

/-- Successor-step formula for the transfinite $n$-critical derived sequence
${}^n\mathrm{Crit}^{\beta+1}(D)$. -/
@[grind =] lemma Ideal.nCritIter_add_one (n : ℕ) (β : Ordinal.{u}) :
    nCritIter D n (β + 1) = {P : Ideal D | P ∈ nCritIter D n β ∧
      map (toInterOverring D (nCritIter D n β)) P ∈ nCritSpectrum ↥(nSpOverring D n β) n} :=
  transfiniteFilterIter_add_one D _ β

/-- At a limit ordinal $\alpha$, ${}^n\mathrm{Crit}^\alpha(D) = \bigcap_{\beta < \alpha}
{}^n\mathrm{Crit}^\beta(D)$. -/
theorem Ideal.nCritIter_of_isSuccLimit (n : ℕ) {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    nCritIter D n α = ⋂ β : Set.Iio α, nCritIter D n β.val :=
  transfiniteFilterIter_of_isSuccLimit D _ hα

/-- The transfinite $n$-critical derived sequence ${}^n\mathrm{Crit}^\alpha(D)$ is antitone in
$\alpha$. -/
theorem Ideal.nCritIter_antitone (n : ℕ) : Antitone (nCritIter D n) :=
  transfiniteFilterIter_antitone D _

/-- The transfinite $n$-SP-derived overring sequence ${}^n T_\alpha(D)$ is monotone in $\alpha$. -/
theorem Ideal.nSpOverring_mono (n : ℕ) : Monotone (nSpOverring D n) := transfiniteOverring_mono D _

/-- The canonical ring isomorphism $D \simeq {}^n T_0(D)$. -/
@[expose] noncomputable def Ideal.equivNSpOverringZero (n : ℕ) : D ≃+* ↥(nSpOverring D n 0) :=
  equivInterOverringOfEq D (nCritIter_zero D n)

/-- Definitional characterization of `Ideal.equivNSpOverringZero`. -/
lemma Ideal.equivNSpOverringZero_def (n : ℕ) :
    equivNSpOverringZero D n = equivInterOverringOfEq D (nCritIter_zero D n) := rfl

/-- Evaluating `Ideal.equivNSpOverringZero` on $a \in D$ gives the image of $a$ in
${}^n T_0(D)$. -/
@[simp, grind =] lemma Ideal.equivNSpOverringZero_apply (n : ℕ) (a : D) :
    equivNSpOverringZero D n a = toInterOverring D (nCritIter D n 0) a := rfl

/-- The inverse of `Ideal.equivNSpOverringZero` sends the image of $a \in D$ in ${}^n T_0(D)$
back to $a$. -/
@[simp, grind =] lemma Ideal.equivNSpOverringZero_symm_toInterOverring (n : ℕ) (a : D) :
    (equivNSpOverringZero D n).symm (toInterOverring D (nCritIter D n 0) a) = a :=
  (equivNSpOverringZero D n).symm_apply_apply a

/-- For any integral domain $D$ and $n \in \mathbb{N}$,
${}^n\mathrm{Crit}^1(D) = {}^n\mathrm{Crit}(D)$. -/
@[simp] theorem Ideal.nCritIter_one_eq_nCritSpectrum (n : ℕ) :
    nCritIter D n 1 = nCritSpectrum D n :=
  transfiniteFilterIter_one_eq D (fun R _ _ ↦ nCritSpectrum R n) (fun _ h ↦ h.1)
    (fun hf ↦ map_mem_nCritSpectrum_iff_of_bijective hf)

/-- The transfinite $\omega$-critical derived sequence ${}^\omega\mathrm{Crit}^\alpha(D)$. -/
@[expose] noncomputable def Ideal.omegaCritIter (α : Ordinal.{u}) : Set (Ideal D) :=
  transfiniteFilterIter D (fun R _ _ ↦ omegaCritSpectrum R) α

/-- Definitional characterization of the transfinite $\omega$-critical derived sequence
${}^\omega\mathrm{Crit}^\alpha(D)$. -/
lemma Ideal.omegaCritIter_def (α : Ordinal.{u}) :
    omegaCritIter D α = transfiniteFilterIter D (fun R _ _ ↦ omegaCritSpectrum R) α := rfl

/-- The transfinite $\omega$-SP overring sequence ${}^\omega T_\alpha(D)$. -/
noncomputable abbrev Ideal.omegaSpOverring (α : Ordinal.{u}) : Subring (FractionRing D) :=
  interOverring D (omegaCritIter D α)

/-- At stage $0$, ${}^\omega\mathrm{Crit}^0(D) = \mathrm{Max}(D)$. -/
@[simp, grind =] lemma Ideal.omegaCritIter_zero : omegaCritIter D 0 = maxSpectrum D :=
  transfiniteFilterIter_zero D _

/-- Successor-step formula for the transfinite $\omega$-critical derived sequence
${}^\omega\mathrm{Crit}^{\beta+1}(D)$. -/
@[grind =] lemma Ideal.omegaCritIter_add_one (β : Ordinal.{u}) :
    omegaCritIter D (β + 1) = {P : Ideal D | P ∈ omegaCritIter D β ∧
      map (toInterOverring D (omegaCritIter D β)) P ∈ omegaCritSpectrum ↥(omegaSpOverring D β)} :=
  transfiniteFilterIter_add_one D _ β

/-- At a limit ordinal $\alpha$, ${}^\omega\mathrm{Crit}^\alpha(D) = \bigcap_{\beta < \alpha}
{}^\omega\mathrm{Crit}^\beta(D)$. -/
theorem Ideal.omegaCritIter_of_isSuccLimit {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    omegaCritIter D α = ⋂ β : Set.Iio α, omegaCritIter D β.val :=
  transfiniteFilterIter_of_isSuccLimit D _ hα

/-- The transfinite $\omega$-critical derived sequence ${}^\omega\mathrm{Crit}^\alpha(D)$ is
antitone in $\alpha$. -/
theorem Ideal.omegaCritIter_antitone : Antitone (omegaCritIter D) :=
  transfiniteFilterIter_antitone D _

/-- The transfinite $\omega$-SP overring sequence ${}^\omega T_\alpha(D)$ is monotone in
$\alpha$. -/
theorem Ideal.omegaSpOverring_mono : Monotone (omegaSpOverring D) := transfiniteOverring_mono D _

/-- The canonical ring isomorphism $D \simeq {}^\omega T_0(D)$. -/
@[expose] noncomputable def Ideal.equivOmegaSpOverringZero : D ≃+* ↥(omegaSpOverring D 0) :=
  equivInterOverringOfEq D (omegaCritIter_zero D)

/-- Definitional characterization of `Ideal.equivOmegaSpOverringZero`. -/
lemma Ideal.equivOmegaSpOverringZero_def :
    equivOmegaSpOverringZero D = equivInterOverringOfEq D (omegaCritIter_zero D) := rfl

/-- Evaluating `Ideal.equivOmegaSpOverringZero` on $a \in D$ gives the image of $a$ in
${}^\omega T_0(D)$. -/
@[simp, grind =] lemma Ideal.equivOmegaSpOverringZero_apply (a : D) :
    equivOmegaSpOverringZero D a = toInterOverring D (omegaCritIter D 0) a := rfl

/-- The inverse of `Ideal.equivOmegaSpOverringZero` sends the image of $a \in D$ in
${}^\omega T_0(D)$ back to $a$. -/
@[simp, grind =] lemma Ideal.equivOmegaSpOverringZero_symm_toInterOverring (a : D) :
    (equivOmegaSpOverringZero D).symm (toInterOverring D (omegaCritIter D 0) a) = a :=
  (equivOmegaSpOverringZero D).symm_apply_apply a

/-- For any integral domain $D$, ${}^\omega\mathrm{Crit}^1(D) = {}^\omega\mathrm{Crit}(D)$. -/
@[simp] theorem Ideal.omegaCritIter_one_eq_omegaCritSpectrum :
    omegaCritIter D 1 = omegaCritSpectrum D :=
  transfiniteFilterIter_one_eq D (fun R _ _ ↦ omegaCritSpectrum R) (fun _ h ↦ h.1)
    (fun hf ↦ map_mem_omegaCritSpectrum_iff_of_bijective hf)

/-- The transfinite critical derived sequence $\mathrm{Crit}^\alpha(D)$. -/
@[expose] noncomputable def Ideal.critIter (α : Ordinal.{u}) : Set (Ideal D) :=
  transfiniteFilterIter D (fun R _ _ ↦ critSpectrum R) α

/-- Definitional characterization of the transfinite critical derived sequence
$\mathrm{Crit}^\alpha(D)$. -/
lemma Ideal.critIter_def (α : Ordinal.{u}) :
    critIter D α = transfiniteFilterIter D (fun R _ _ ↦ critSpectrum R) α := rfl

/-- The transfinite SP-derived overring sequence $T_\alpha(D)$. -/
noncomputable abbrev Ideal.spOverring (α : Ordinal.{u}) : Subring (FractionRing D) :=
  interOverring D (critIter D α)

/-- At stage $0$, $\mathrm{Crit}^0(D) = \mathrm{Max}(D)$. -/
@[simp, grind =] lemma Ideal.critIter_zero : critIter D 0 = maxSpectrum D :=
  transfiniteFilterIter_zero D _

/-- Successor-step formula for the transfinite critical derived sequence
$\mathrm{Crit}^{\beta+1}(D)$. -/
@[grind =] lemma Ideal.critIter_add_one (β : Ordinal.{u}) :
    critIter D (β + 1) = {P : Ideal D | P ∈ critIter D β ∧
      map (toInterOverring D (critIter D β)) P ∈ critSpectrum ↥(spOverring D β)} :=
  transfiniteFilterIter_add_one D _ β

/-- At a limit ordinal $\alpha$, $\mathrm{Crit}^\alpha(D) = \bigcap_{\beta < \alpha}
\mathrm{Crit}^\beta(D)$. -/
theorem Ideal.critIter_of_isSuccLimit {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    critIter D α = ⋂ β : Set.Iio α, critIter D β.val :=
  transfiniteFilterIter_of_isSuccLimit D _ hα

/-- The transfinite critical derived sequence $\mathrm{Crit}^\alpha(D)$ is antitone in $\alpha$. -/
theorem Ideal.critIter_antitone : Antitone (critIter D) := transfiniteFilterIter_antitone D _

/-- The transfinite SP-derived overring sequence $T_\alpha(D)$ is monotone in $\alpha$. -/
theorem Ideal.spOverring_mono : Monotone (spOverring D) := transfiniteOverring_mono D _

/-- Every stage $\mathrm{Crit}^\alpha(D)$ of the critical derived sequence is contained in
$\mathrm{Max}(D)$. -/
theorem Ideal.critIter_subset_maxSpectrum (α : Ordinal.{u}) : critIter D α ⊆ maxSpectrum D := by
  simpa only [critIter_zero] using critIter_antitone D zero_le

/-- The canonical ring isomorphism $D \simeq T_0(D)$. -/
@[expose] noncomputable def Ideal.equivSpOverringZero : D ≃+* ↥(spOverring D 0) :=
  equivInterOverringOfEq D (critIter_zero D)

/-- Definitional characterization of `Ideal.equivSpOverringZero`. -/
lemma Ideal.equivSpOverringZero_def :
    equivSpOverringZero D = equivInterOverringOfEq D (critIter_zero D) := rfl

/-- Evaluating `Ideal.equivSpOverringZero` on $a \in D$ gives the image of $a$ in $T_0(D)$. -/
@[simp, grind =] lemma Ideal.equivSpOverringZero_apply (a : D) :
    equivSpOverringZero D a = toInterOverring D (critIter D 0) a := rfl

/-- The inverse of `Ideal.equivSpOverringZero` sends the image of $a \in D$ in $T_0(D)$ back to
$a$. -/
@[simp, grind =] lemma Ideal.equivSpOverringZero_symm_toInterOverring (a : D) :
    (equivSpOverringZero D).symm (toInterOverring D (critIter D 0) a) = a :=
  (equivSpOverringZero D).symm_apply_apply a

/-- For any integral domain $D$, $\mathrm{Crit}^1(D) = \mathrm{Crit}(D)$. -/
@[simp] theorem Ideal.critIter_one_eq_critSpectrum : critIter D 1 = critSpectrum D :=
  transfiniteFilterIter_one_eq D (fun R _ _ ↦ critSpectrum R) (fun _ h ↦ h.1)
    (fun hf ↦ map_mem_critSpectrum_iff_of_bijective hf)

/-- When $\mathrm{Crit}(D) = \mathrm{Max}(D)$, every transfinite critical derived set
$\mathrm{Crit}^\alpha(D)$ equals $\mathrm{Max}(D)$. -/
theorem Ideal.critIter_eq_maxSpectrum_of_critSpectrum_eq (h : critSpectrum D = maxSpectrum D)
    (α : Ordinal.{u}) : critIter D α = maxSpectrum D := by
  induction α using Ordinal.limitRecOn with
  | zero => exact critIter_zero D
  | add_one β ih =>
    rw [critIter_add_one]; ext P
    have heq : map (toInterOverring D (critIter D β)) P ∈ critSpectrum ↥(spOverring D β) ↔
        P ∈ critSpectrum D :=
      map_mem_critSpectrum_iff_of_bijective (equivInterOverringOfEq D ih).bijective
    rw [Set.mem_ofPred_eq, heq, ih, h, and_self]
  | limit o ho ih =>
    rw [critIter_of_isSuccLimit D ho]
    have h0 : (0 : Ordinal.{u}) < o := pos_iff_ne_zero.mpr ho.ne_bot
    ext P; simp only [Set.mem_iInter, Subtype.forall]
    exact ⟨fun hP ↦ ih 0 h0 ▸ hP 0 h0, fun hP β hβ ↦ (ih β hβ).symm ▸ hP⟩

/-- For every ordinal $\alpha$, $\mathrm{Crit}^\alpha(D) = \emptyset$ if and only if
$T_\alpha(D) = \top$. -/
theorem Ideal.critIter_eq_empty_iff_spOverring_eq_top (α : Ordinal.{u}) :
    critIter D α = ∅ ↔ spOverring D α = ⊤ :=
  (interOverring_eq_top_iff D (critIter_subset_maxSpectrum D α)).symm

/-- An integral domain $D$ has *SP-rank* $\alpha$ if $\alpha$ is the least ordinal with
$\mathrm{Crit}^\alpha(D) = \emptyset$. -/
@[expose] def HasSPRank (α : Ordinal.{u}) : Prop :=
  critIter D α = ∅ ∧ ∀ β < α, (critIter D β).Nonempty

/-- Definitional characterization of `HasSPRank`. -/
@[grind =] lemma hasSPRank_iff (α : Ordinal.{u}) :
    HasSPRank D α ↔ critIter D α = ∅ ∧ ∀ β < α, (critIter D β).Nonempty := Iff.rfl

/-- The *SP-rank* $\inf \{\alpha \mid \mathrm{Crit}^\alpha(D) = \emptyset\}$ of an integral
domain $D$. -/
@[expose] noncomputable def spRank : Ordinal.{u} := sInf {α : Ordinal.{u} | critIter D α = ∅}

/-- Definitional characterization of `spRank`. -/
lemma spRank_def : spRank D = sInf {α : Ordinal.{u} | critIter D α = ∅} := rfl

/-- An integral domain $D$ has SP-rank $\alpha$ if and only if $\alpha$ is the least ordinal with
$T_\alpha(D) = \top$. -/
theorem hasSPRank_iff_spOverring (α : Ordinal.{u}) :
    HasSPRank D α ↔ spOverring D α = ⊤ ∧ ∀ β < α, spOverring D β ≠ ⊤ := by
  rw [HasSPRank, critIter_eq_empty_iff_spOverring_eq_top]
  refine and_congr_right' (forall₂_congr fun β _ ↦ ?_)
  rw [← Set.ne_empty_iff_nonempty, not_iff_not, critIter_eq_empty_iff_spOverring_eq_top]

/-- An integral domain $D$ has SP-rank $0$ if and only if $D$ is a field. -/
theorem hasSPRank_zero_iff_isField : HasSPRank D 0 ↔ IsField D := by
  simp [HasSPRank, maxSpectrum_eq_empty_iff_isField]

/-- An integral domain $D$ has SP-rank $1$ if and only if $D$ is not a field and
$\mathrm{Crit}^1(D) = \emptyset$. -/
theorem hasSPRank_one_iff : HasSPRank D 1 ↔ ¬ IsField D ∧ critIter D 1 = ∅ := by
  rw [HasSPRank, and_comm]
  refine and_congr_left' ⟨fun h ↦ ?_, fun hF β hβ ↦ ?_⟩
  · rw [← maxSpectrum_nonempty_iff_not_isField, ← critIter_zero]
    exact h 0 zero_lt_one
  · obtain rfl : β = 0 := Order.lt_one_iff.mp hβ
    rw [critIter_zero]; exact (maxSpectrum_nonempty_iff_not_isField D).mpr hF

/-- Every principal ideal domain $D$ that is not a field has SP-rank $1$. -/
theorem hasSPRank_one_of_isPrincipalIdealRing [IsPrincipalIdealRing D] (hF : ¬ IsField D) :
    HasSPRank D 1 :=
  (hasSPRank_one_iff D).mpr ⟨hF,
    (critIter_one_eq_critSpectrum D).trans (critSpectrum_eq_empty_of_isPrincipalIdealRing D)⟩

private lemma Ideal.exists_mul_toInterOverring_eq {S : Set (Ideal D)} {M : Ideal D} (hMS : M ∈ S)
    [M.IsPrime] (z : ↥(interOverring D S)) :
    ∃ a s : D, s ∉ M ∧ z * toInterOverring D S s = toInterOverring D S a := by
  have hzM : (z : FractionRing D) ∈ localOverring D M :=
    (mem_interOverring_iff D).mp z.property M hMS
  rcases (mem_localOverring_iff_of_isPrime D).mp hzM with ⟨a, s, hsM, hzs⟩
  have hmap_s0 : algebraMap D (FractionRing D) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective D _)).mpr fun h ↦ hsM (h ▸ M.zero_mem)
  refine ⟨a, s, hsM, ?_⟩; ext; simp only [Subring.coe_mul, coe_toInterOverring_apply]
  rw [hzs, mul_assoc, inv_mul_cancel₀ hmap_s0, mul_one]

private lemma Ideal.exists_frac_of_mem_map_toInterOverring {S : Set (Ideal D)} {M : Ideal D}
    (hMS : M ∈ S) [M.IsPrime] {z : ↥(interOverring D S)} (hz : z ∈ map (toInterOverring D S) M) :
    ∃ a s : D, a ∈ M ∧ s ∉ M ∧ (z : FractionRing D) =
      algebraMap D (FractionRing D) a * (algebraMap D (FractionRing D) s)⁻¹ := by
  have hinj := IsFractionRing.injective D (FractionRing D)
  induction hz using Submodule.span_induction with
  | mem y hy => rcases hy with ⟨a, haM, rfl⟩; exact ⟨a, 1, haM, IsPrime.one_notMem ‹_›, by simp⟩
  | zero => exact ⟨0, 1, M.zero_mem, IsPrime.one_notMem ‹_›, by simp⟩
  | add y₁ y₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨a₁, s₁, ha₁, hs₁, hy₁⟩; rcases ih₂ with ⟨a₂, s₂, ha₂, hs₂, hy₂⟩
    have hs₁0 : algebraMap D (FractionRing D) s₁ ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr fun h ↦ hs₁ (h ▸ M.zero_mem)
    have hs₂0 : algebraMap D (FractionRing D) s₂ ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr fun h ↦ hs₂ (h ▸ M.zero_mem)
    refine ⟨a₁ * s₂ + a₂ * s₁, s₁ * s₂,
      M.add_mem (M.mul_mem_right s₂ ha₁) (M.mul_mem_right s₁ ha₂),
      fun hmul ↦ (IsPrime.mem_or_mem ‹_› hmul).elim hs₁ hs₂, ?_⟩
    push_cast; rw [hy₁, hy₂]; apply mul_right_cancel₀ (mul_ne_zero hs₁0 hs₂0)
    have h1 := inv_mul_cancel₀ hs₁0; have h2 := inv_mul_cancel₀ hs₂0
    have h12 := inv_mul_cancel₀ (mul_ne_zero hs₁0 hs₂0)
    linear_combination
      algebraMap D (FractionRing D) a₁ * algebraMap D (FractionRing D) s₂ * h1 +
        algebraMap D (FractionRing D) a₂ * algebraMap D (FractionRing D) s₁ * h2 -
        (algebraMap D (FractionRing D) a₁ * algebraMap D (FractionRing D) s₂ +
          algebraMap D (FractionRing D) a₂ * algebraMap D (FractionRing D) s₁) * h12
  | smul c y _ ih =>
    rcases ih with ⟨a, s, ha, hs, hy⟩
    have hcM : (c : FractionRing D) ∈ localOverring D M :=
      (mem_interOverring_iff D).mp c.property M hMS
    rcases (mem_localOverring_iff_of_isPrime D).mp hcM with ⟨b, t, ht, hc⟩
    refine ⟨b * a, t * s, M.mul_mem_left b ha,
      fun hmul ↦ (IsPrime.mem_or_mem ‹_› hmul).elim ht hs, ?_⟩
    rw [smul_eq_mul, Subring.coe_mul, hc, hy, map_mul, map_mul, mul_inv_rev]; ring

/-- For any set of ideals $S$ of $D$ and any prime ideal $M \in S$ (in particular, when
$S \subseteq \mathrm{Max}(D)$), the contraction of the extended ideal $M T_S$ along $D \to T_S$
is $M$. -/
@[simp] theorem Ideal.comap_toInterOverring_map_eq_self {S : Set (Ideal D)} {M : Ideal D}
    (hMS : M ∈ S) [M.IsPrime] :
    comap (toInterOverring D S) (map (toInterOverring D S) M) = M := by
  have hinj := IsFractionRing.injective D (FractionRing D)
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ mem_map_of_mem _ hx⟩
  obtain ⟨a, s, haM, hsM, heq⟩ := exists_frac_of_mem_map_toInterOverring D hMS hx
  have hs0 : algebraMap D (FractionRing D) s ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr fun h ↦ hsM (h ▸ M.zero_mem)
  have hxs : x * s = a := hinj (by
    rw [map_mul, ← coe_toInterOverring_apply D S x, heq, mul_assoc, inv_mul_cancel₀ hs0, mul_one])
  exact (IsPrime.mem_or_mem ‹_› (hxs.symm ▸ haM)).resolve_right hsM

/-- For any set of ideals $S$ of $D$ and any prime ideal $M \in S$ whose extension $Q = M T_S$ is
prime in $T_S$, the canonical local ring homomorphism $D_M \to (T_S)_Q$ is bijective. -/
theorem Ideal.localRingHom_toInterOverring_bijective {S : Set (Ideal D)} {M : Ideal D}
    (hMS : M ∈ S) [M.IsPrime] [(map (toInterOverring D S) M).IsPrime] :
    Function.Bijective (Localization.localRingHom M (map (toInterOverring D S) M)
      (toInterOverring D S) (comap_toInterOverring_map_eq_self D hMS).symm) := by
  let f := toInterOverring D S; let Q := map f M
  have h_comap : M = comap f Q := (comap_toInterOverring_map_eq_self D hMS).symm
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro w hw
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl w
    rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hw
    rcases hw with ⟨⟨y, hyQ⟩, hy_eq⟩
    have hy0 : y ≠ 0 := fun h ↦ hyQ (h ▸ Q.zero_mem)
    have hfa0 : f a = 0 := (mul_eq_zero.mp hy_eq).resolve_left hy0
    have ha0 : a = 0 := toInterOverring_injective D S (hfa0.trans (map_zero f).symm)
    simp [ha0]
  · intro w
    obtain ⟨⟨z, y, hyQ⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl w
    obtain ⟨a₁, s₁, hs₁M, hz⟩ := exists_mul_toInterOverring_eq D hMS z
    obtain ⟨a₂, s₂, hs₂M, hy⟩ := exists_mul_toInterOverring_eq D hMS y
    have hfa₂Q : f a₂ ∉ Q := hy ▸ Q.primeCompl.mul_mem hyQ fun h ↦ hs₂M (h_comap.symm ▸ h)
    have ha₂M : a₂ ∉ M := fun h ↦ hfa₂Q (mem_map_of_mem f h)
    refine ⟨IsLocalization.mk' (Localization.AtPrime M) (a₁ * s₂)
      ⟨s₁ * a₂, M.primeCompl.mul_mem hs₁M ha₂M⟩, ?_⟩
    rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_iff_eq]; congr 1
    calc y * f (a₁ * s₂)
        = f a₁ * (y * f s₂) := by rw [map_mul]; ring
      _ = (z * f s₁) * f a₂ := by rw [← hz, ← hy]
      _ = f (s₁ * a₂) * z := by rw [map_mul]; ring

/-- The canonical ring isomorphism $D_M \simeq (T_S)_{M T_S}$ for a set of ideals $S$ of $D$
and a prime ideal $M \in S$ whose extension $M T_S$ is prime in $T_S$. -/
@[expose] noncomputable def Ideal.localizationAtPrimeEquivInterOverring {S : Set (Ideal D)}
    {M : Ideal D} (hMS : M ∈ S) [M.IsPrime] [(map (toInterOverring D S) M).IsPrime] :
    Localization.AtPrime M ≃+* Localization.AtPrime (map (toInterOverring D S) M) :=
  RingEquiv.ofBijective (Localization.localRingHom M (map (toInterOverring D S) M)
    (toInterOverring D S) (comap_toInterOverring_map_eq_self D hMS).symm)
    (localRingHom_toInterOverring_bijective D hMS)

/-- Definitional characterization of `Ideal.localizationAtPrimeEquivInterOverring`. -/
lemma Ideal.localizationAtPrimeEquivInterOverring_def {S : Set (Ideal D)} {M : Ideal D}
    (hMS : M ∈ S) [M.IsPrime] [(map (toInterOverring D S) M).IsPrime] :
    localizationAtPrimeEquivInterOverring D hMS =
      RingEquiv.ofBijective (Localization.localRingHom M (map (toInterOverring D S) M)
        (toInterOverring D S) (comap_toInterOverring_map_eq_self D hMS).symm)
        (localRingHom_toInterOverring_bijective D hMS) := rfl

/-- Evaluating `Ideal.localizationAtPrimeEquivInterOverring` agrees with the canonical local ring
homomorphism $D_M \to (T_S)_{M T_S}$. -/
@[simp, grind =] lemma Ideal.localizationAtPrimeEquivInterOverring_apply {S : Set (Ideal D)}
    {M : Ideal D} (hMS : M ∈ S) [M.IsPrime] [(map (toInterOverring D S) M).IsPrime]
    (w : Localization.AtPrime M) :
    localizationAtPrimeEquivInterOverring D hMS w =
      Localization.localRingHom M (map (toInterOverring D S) M)
        (toInterOverring D S) (comap_toInterOverring_map_eq_self D hMS).symm w := rfl

/-- The inverse of `Ideal.localizationAtPrimeEquivInterOverring` sends the image of $a \in D$ in
$(T_S)_{M T_S}$ back to its image in $D_M$. -/
@[simp, grind =] lemma Ideal.localizationAtPrimeEquivInterOverring_symm_algebraMap
    {S : Set (Ideal D)} {M : Ideal D} (hMS : M ∈ S) [M.IsPrime]
    [(map (toInterOverring D S) M).IsPrime] (a : D) :
    (localizationAtPrimeEquivInterOverring D hMS).symm
      (algebraMap ↥(interOverring D S) (Localization.AtPrime (map (toInterOverring D S) M))
        (toInterOverring D S a)) = algebraMap D (Localization.AtPrime M) a := by
  have h : localizationAtPrimeEquivInterOverring D hMS
      (algebraMap D (Localization.AtPrime M) a) =
      algebraMap ↥(interOverring D S) (Localization.AtPrime (map (toInterOverring D S) M))
        (toInterOverring D S a) :=
    Localization.localRingHom_to_map M (map (toInterOverring D S) M)
      (toInterOverring D S) (comap_toInterOverring_map_eq_self D hMS).symm a
  rw [← h, RingEquiv.symm_apply_apply]

/-- Under extension and contraction hypotheses on $S$, every $Q \in \mathrm{Max}(T_S)$ is the
extension of its contraction to $D$. -/
theorem Ideal.map_comap_toInterOverring_eq_self {S : Set (Ideal D)}
    (h_ext : ∀ M ∈ S, map (toInterOverring D S) M ∈ maxSpectrum ↥(interOverring D S))
    (h_con : ∀ Q ∈ maxSpectrum ↥(interOverring D S), comap (toInterOverring D S) Q ∈ S)
    {Q : Ideal ↥(interOverring D S)} (hQ : Q ∈ maxSpectrum ↥(interOverring D S)) :
    map (toInterOverring D S) (comap (toInterOverring D S) Q) = Q :=
  (h_ext _ (h_con Q hQ)).1.eq_of_le hQ.1.ne_top map_comap_le

/-- Under extension and contraction hypotheses on $S$, the maximal spectrum $\mathrm{Max}(T_S)$
equals the image of $S$ under ideal extension. -/
theorem Ideal.maxSpectrum_interOverring_eq_image {S : Set (Ideal D)}
    (h_ext : ∀ M ∈ S, map (toInterOverring D S) M ∈ maxSpectrum ↥(interOverring D S))
    (h_con : ∀ Q ∈ maxSpectrum ↥(interOverring D S), comap (toInterOverring D S) Q ∈ S) :
    maxSpectrum ↥(interOverring D S) = map (toInterOverring D S) '' S := by
  ext Q
  exact ⟨fun hQ ↦ ⟨comap (toInterOverring D S) Q, h_con Q hQ,
    map_comap_toInterOverring_eq_self D h_ext h_con hQ⟩, fun ⟨M, hM, h⟩ ↦ h ▸ h_ext M hM⟩

/-- The canonical bijection $S \simeq \mathrm{Max}(T_S)$ given by ideal extension and
contraction when $S \subseteq \mathrm{Max}(D)$. -/
@[expose] noncomputable def Ideal.equivMaxSpectrumInterOverring {S : Set (Ideal D)}
    (hS : S ⊆ maxSpectrum D)
    (h_ext : ∀ M ∈ S, map (toInterOverring D S) M ∈ maxSpectrum ↥(interOverring D S))
    (h_con : ∀ Q ∈ maxSpectrum ↥(interOverring D S), comap (toInterOverring D S) Q ∈ S) :
    S ≃ maxSpectrum ↥(interOverring D S) where
  toFun M := ⟨map (toInterOverring D S) M.val, h_ext M.val M.property⟩
  invFun Q := ⟨comap (toInterOverring D S) Q.val, h_con Q.val Q.property⟩
  left_inv M := by
    have := (hS M.property).1.isPrime
    exact Subtype.ext (comap_toInterOverring_map_eq_self D M.property)
  right_inv Q := Subtype.ext (map_comap_toInterOverring_eq_self D h_ext h_con Q.property)

/-- Definitional characterization of `Ideal.equivMaxSpectrumInterOverring`. -/
lemma Ideal.equivMaxSpectrumInterOverring_def {S : Set (Ideal D)} (hS : S ⊆ maxSpectrum D)
    (h_ext : ∀ M ∈ S, map (toInterOverring D S) M ∈ maxSpectrum ↥(interOverring D S))
    (h_con : ∀ Q ∈ maxSpectrum ↥(interOverring D S), comap (toInterOverring D S) Q ∈ S) :
    equivMaxSpectrumInterOverring D hS h_ext h_con =
      { toFun := fun M ↦ ⟨map (toInterOverring D S) M.val, h_ext M.val M.property⟩
        invFun := fun Q ↦ ⟨comap (toInterOverring D S) Q.val, h_con Q.val Q.property⟩
        left_inv := fun M ↦ by
          have := (hS M.property).1.isPrime
          exact Subtype.ext (comap_toInterOverring_map_eq_self D M.property)
        right_inv := fun Q ↦
          Subtype.ext (map_comap_toInterOverring_eq_self D h_ext h_con Q.property) } := rfl

/-- Evaluating `Ideal.equivMaxSpectrumInterOverring` at $M \in S$ extends $M$ to $M T_S$. -/
@[simp, grind =] lemma Ideal.coe_equivMaxSpectrumInterOverring_apply {S : Set (Ideal D)}
    (hS : S ⊆ maxSpectrum D)
    (h_ext : ∀ M ∈ S, map (toInterOverring D S) M ∈ maxSpectrum ↥(interOverring D S))
    (h_con : ∀ Q ∈ maxSpectrum ↥(interOverring D S), comap (toInterOverring D S) Q ∈ S) (M : S) :
    (equivMaxSpectrumInterOverring D hS h_ext h_con M : Ideal ↥(interOverring D S)) =
      map (toInterOverring D S) M.val := rfl

/-- Evaluating the inverse of `Ideal.equivMaxSpectrumInterOverring` at $Q \in \mathrm{Max}(T_S)$
contracts $Q$ to $D$. -/
@[simp, grind =] lemma Ideal.coe_equivMaxSpectrumInterOverring_symm_apply {S : Set (Ideal D)}
    (hS : S ⊆ maxSpectrum D)
    (h_ext : ∀ M ∈ S, map (toInterOverring D S) M ∈ maxSpectrum ↥(interOverring D S))
    (h_con : ∀ Q ∈ maxSpectrum ↥(interOverring D S), comap (toInterOverring D S) Q ∈ S)
    (Q : maxSpectrum ↥(interOverring D S)) :
    ((equivMaxSpectrumInterOverring D hS h_ext h_con).symm Q : Ideal D) =
      comap (toInterOverring D S) Q.val := rfl

/-- Under extension and contraction hypotheses on $\mathrm{Crit}^\alpha(D)$, the maximal spectrum
$\mathrm{Max}(T_\alpha(D))$ is the image of $\mathrm{Crit}^\alpha(D)$ under ideal extension. -/
theorem Ideal.maxSpectrum_spOverring_eq_image (α : Ordinal.{u}) (h_ext : ∀ M ∈ critIter D α,
      map (toInterOverring D (critIter D α)) M ∈ maxSpectrum ↥(spOverring D α))
    (h_con : ∀ Q ∈ maxSpectrum ↥(spOverring D α),
      comap (toInterOverring D (critIter D α)) Q ∈ critIter D α) :
    maxSpectrum ↥(spOverring D α) = map (toInterOverring D (critIter D α)) '' critIter D α :=
  maxSpectrum_interOverring_eq_image D h_ext h_con

/-- The canonical bijection $\mathrm{Crit}^\alpha(D) \simeq \mathrm{Max}(T_\alpha(D))$ given by
ideal extension and contraction. -/
@[expose] noncomputable def Ideal.equivMaxSpectrumSpOverring (α : Ordinal.{u})
    (h_ext : ∀ M ∈ critIter D α,
      map (toInterOverring D (critIter D α)) M ∈ maxSpectrum ↥(spOverring D α))
    (h_con : ∀ Q ∈ maxSpectrum ↥(spOverring D α),
      comap (toInterOverring D (critIter D α)) Q ∈ critIter D α) :
    critIter D α ≃ maxSpectrum ↥(spOverring D α) :=
  equivMaxSpectrumInterOverring D (critIter_subset_maxSpectrum D α) h_ext h_con

/-- Definitional characterization of `Ideal.equivMaxSpectrumSpOverring`. -/
lemma Ideal.equivMaxSpectrumSpOverring_def (α : Ordinal.{u}) (h_ext : ∀ M ∈ critIter D α,
      map (toInterOverring D (critIter D α)) M ∈ maxSpectrum ↥(spOverring D α))
    (h_con : ∀ Q ∈ maxSpectrum ↥(spOverring D α),
      comap (toInterOverring D (critIter D α)) Q ∈ critIter D α) :
    equivMaxSpectrumSpOverring D α h_ext h_con =
      equivMaxSpectrumInterOverring D (critIter_subset_maxSpectrum D α) h_ext h_con := rfl

/-- Evaluating `Ideal.equivMaxSpectrumSpOverring` at $M \in \mathrm{Crit}^\alpha(D)$ extends
$M$ to $M T_\alpha(D)$. -/
@[simp, grind =] lemma Ideal.coe_equivMaxSpectrumSpOverring_apply (α : Ordinal.{u})
    (h_ext : ∀ M ∈ critIter D α,
      map (toInterOverring D (critIter D α)) M ∈ maxSpectrum ↥(spOverring D α))
    (h_con : ∀ Q ∈ maxSpectrum ↥(spOverring D α),
      comap (toInterOverring D (critIter D α)) Q ∈ critIter D α) (M : critIter D α) :
    (equivMaxSpectrumSpOverring D α h_ext h_con M : Ideal ↥(spOverring D α)) =
      map (toInterOverring D (critIter D α)) M.val := rfl

/-- Evaluating the inverse of `Ideal.equivMaxSpectrumSpOverring` at
$Q \in \mathrm{Max}(T_\alpha(D))$ contracts $Q$ to $D$. -/
@[simp, grind =] lemma Ideal.coe_equivMaxSpectrumSpOverring_symm_apply (α : Ordinal.{u})
    (h_ext : ∀ M ∈ critIter D α,
      map (toInterOverring D (critIter D α)) M ∈ maxSpectrum ↥(spOverring D α))
    (h_con : ∀ Q ∈ maxSpectrum ↥(spOverring D α),
      comap (toInterOverring D (critIter D α)) Q ∈ critIter D α)
    (Q : maxSpectrum ↥(spOverring D α)) :
    ((equivMaxSpectrumSpOverring D α h_ext h_con).symm Q : Ideal D) =
      comap (toInterOverring D (critIter D α)) Q.val := rfl

/-- Every transfinite derived sequence $\mathcal{F}^\alpha(D)$ stabilizes at some successor step
$\alpha + 1$. -/
theorem Ideal.exists_transfiniteFilterIter_add_one_eq
    (F : ∀ (R : Type u) [CommRing R] [IsDomain R], Set (Ideal R)) :
    ∃ α : Ordinal.{u}, transfiniteFilterIter D F (α + 1) = transfiniteFilterIter D F α := by
  have hF := transfiniteFilterIter_antitone D F
  by_contra! hne
  have hex : ∀ β : Ordinal.{u},
      (transfiniteFilterIter D F β \ transfiniteFilterIter D F (β + 1)).Nonempty := fun β ↦ by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    refine hne β (Set.Subset.antisymm (hF (Order.le_succ β)) fun x hx ↦ ?_)
    by_contra hx'; exact Set.eq_empty_iff_forall_notMem.mp h x ⟨hx, hx'⟩
  choose f hf using hex
  refine not_injective_of_ordinal f fun β₁ β₂ heq ↦ ?_
  rcases lt_trichotomy β₁ β₂ with hlt | rfl | hlt
  · exact False.elim ((hf β₁).2 (heq ▸ hF (Order.succ_le_of_lt hlt) (hf β₂).1))
  · rfl
  · exact False.elim ((hf β₂).2 (heq.symm ▸ hF (Order.succ_le_of_lt hlt) (hf β₁).1))

/-- Every transfinite overring sequence $T_\alpha^{\mathcal{F}}(D)$ stabilizes at some successor
step $\alpha + 1$. -/
theorem Ideal.exists_transfiniteOverring_add_one_eq
    (F : ∀ (R : Type u) [CommRing R] [IsDomain R], Set (Ideal R)) :
    ∃ α : Ordinal.{u}, transfiniteOverring D F (α + 1) = transfiniteOverring D F α :=
  let ⟨α, hα⟩ := exists_transfiniteFilterIter_add_one_eq D F
  ⟨α, by simp only [transfiniteOverring, hα]⟩

/-- The transfinite $n$-critical derived sequence ${}^n\mathrm{Crit}^\alpha(D)$ stabilizes at some
successor step $\alpha + 1$. -/
theorem Ideal.exists_nCritIter_add_one_eq (n : ℕ) :
    ∃ α : Ordinal.{u}, nCritIter D n (α + 1) = nCritIter D n α :=
  exists_transfiniteFilterIter_add_one_eq D (fun R _ _ ↦ nCritSpectrum R n)

/-- The transfinite $n$-SP overring sequence ${}^n T_\alpha(D)$ stabilizes at some successor step
$\alpha + 1$. -/
theorem Ideal.exists_nSpOverring_add_one_eq (n : ℕ) :
    ∃ α : Ordinal.{u}, nSpOverring D n (α + 1) = nSpOverring D n α :=
  exists_transfiniteOverring_add_one_eq D (fun R _ _ ↦ nCritSpectrum R n)

/-- The transfinite $\omega$-critical derived sequence ${}^\omega\mathrm{Crit}^\alpha(D)$
stabilizes at some successor step $\alpha + 1$. -/
theorem Ideal.exists_omegaCritIter_add_one_eq :
    ∃ α : Ordinal.{u}, omegaCritIter D (α + 1) = omegaCritIter D α :=
  exists_transfiniteFilterIter_add_one_eq D (fun R _ _ ↦ omegaCritSpectrum R)

/-- The transfinite $\omega$-SP overring sequence ${}^\omega T_\alpha(D)$ stabilizes at some
successor step $\alpha + 1$. -/
theorem Ideal.exists_omegaSpOverring_add_one_eq :
    ∃ α : Ordinal.{u}, omegaSpOverring D (α + 1) = omegaSpOverring D α :=
  exists_transfiniteOverring_add_one_eq D (fun R _ _ ↦ omegaCritSpectrum R)

/-- The transfinite critical derived sequence $\mathrm{Crit}^\alpha(D)$ stabilizes at some
successor step $\alpha + 1$. -/
theorem Ideal.exists_critIter_add_one_eq : ∃ α : Ordinal.{u}, critIter D (α + 1) = critIter D α :=
  exists_transfiniteFilterIter_add_one_eq D (fun R _ _ ↦ critSpectrum R)

/-- The transfinite SP-derived overring sequence $T_\alpha(D)$ stabilizes at some successor step
$\alpha + 1$. -/
theorem Ideal.exists_spOverring_add_one_eq :
    ∃ α : Ordinal.{u}, spOverring D (α + 1) = spOverring D α :=
  exists_transfiniteOverring_add_one_eq D (fun R _ _ ↦ critSpectrum R)

/-- If $\mathrm{Crit}^\alpha(D) = \emptyset$ for some ordinal $\alpha$, then $D$ has SP-rank equal
to `spRank` of $D$. -/
theorem hasSPRank_spRank_of_exists (h : ∃ α : Ordinal.{u}, critIter D α = ∅) :
    HasSPRank D (spRank D) :=
  let ⟨α, hα⟩ := h
  ⟨csInf_mem (s := {α : Ordinal.{u} | critIter D α = ∅}) ⟨α, hα⟩, fun _ hβ ↦
    Set.ne_empty_iff_nonempty.mp
      (notMem_of_lt_csInf (s := {α : Ordinal.{u} | critIter D α = ∅}) hβ (OrderBot.bddBelow _))⟩
end OverringAndSPRank

section DedekindOverring
/-- Over a Dedekind domain $D$, every intersection overring $T_S \subseteq \mathrm{Frac}(D)$ is
integrally closed in its fraction field. -/
theorem IsDedekindDomain.isIntegrallyClosed_interOverring {D : Type*} [CommRing D]
    [IsDedekindDomain D] (S : Set (Ideal D)) : IsIntegrallyClosed ↥(Ideal.interOverring D S) := by
  let A : Subalgebra D (FractionRing D) :=
    { Ideal.interOverring D S with algebraMap_mem' := Ideal.algebraMap_mem_interOverring D S }
  exact (Subalgebra.isIntegrallyClosed_overring A).of_equiv (RingEquiv.subringCongr rfl)
end DedekindOverring

section OverringDotNotation
open Ideal

/- Explicit universe `u` matches the universe level of `Ordinal.{u}` in `HasSPRank` and
`Ideal.spOverring`. -/
universe u
variable {D : Type u} [CommRing D] [IsDomain D]

/-- If an integral domain $D$ has SP-rank $\alpha$, then its SP-rank invariant equals $\alpha$. -/
theorem HasSPRank.spRank_eq {α : Ordinal.{u}} (h : HasSPRank D α) : spRank D = α := by
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) h.1) (le_csInf ⟨α, h.1⟩ fun β hβ ↦ ?_)
  by_contra! hlt; exact (h.2 β hlt).ne_empty hβ

/-- Every field (represented as an integral domain satisfying `IsField`) has SP-rank $0$. -/
theorem spRank_eq_zero_of_isField (hF : IsField D) : spRank D = 0 :=
  ((hasSPRank_zero_iff_isField D).mpr hF).spRank_eq

/-- Every principal ideal domain $D$ that is not a field has `spRank` equal to $1$. -/
theorem spRank_eq_one_of_isPrincipalIdealRing [IsPrincipalIdealRing D] (hF : ¬ IsField D) :
    spRank D = 1 :=
  (hasSPRank_one_of_isPrincipalIdealRing D hF).spRank_eq

/-- Every almost Dedekind SP-domain $D$ that is not a field has SP-rank $1$. -/
theorem IsSPDomain.hasSPRank_one (hD : IsAlmostDedekindDomain D) (hSP : IsSPDomain D)
    (hF : ¬ IsField D) : HasSPRank D 1 := by
  rw [hasSPRank_one_iff, critIter_one_eq_critSpectrum]
  exact ⟨hF, hSP.critSpectrum_eq_empty hD⟩

/-- Every almost Dedekind SP-domain $D$ that is not a field has `spRank` equal to $1$. -/
theorem IsSPDomain.spRank_eq_one (hD : IsAlmostDedekindDomain D) (hSP : IsSPDomain D)
    (hF : ¬ IsField D) : spRank D = 1 :=
  (hSP.hasSPRank_one hD hF).spRank_eq

/-- If $D$ is an almost Dedekind domain and $S \subseteq \mathrm{Max}(D)$ satisfies extension and
contraction along $D \to T_S$, then $T_S$ is an almost Dedekind domain. -/
theorem IsAlmostDedekindDomain.interOverring (hD : IsAlmostDedekindDomain D) {S : Set (Ideal D)}
    (hS : S ⊆ maxSpectrum D)
    (h_ext : ∀ M ∈ S, map (toInterOverring D S) M ∈ maxSpectrum ↥(Ideal.interOverring D S))
    (h_con : ∀ Q ∈ maxSpectrum ↥(Ideal.interOverring D S), comap (toInterOverring D S) Q ∈ S) :
    IsAlmostDedekindDomain ↥(Ideal.interOverring D S) := by
  rw [isAlmostDedekindDomain_iff_maxSpectrum]; rintro ⟨Q, hQ⟩
  have hQ_img : Q ∈ map (toInterOverring D S) '' S := by
    rwa [← maxSpectrum_interOverring_eq_image D h_ext h_con]
  rcases hQ_img with ⟨M, hMS, rfl⟩
  have : M.IsMaximal := (hS hMS).1; have := hQ.1.isPrime; have := hD M (hS hMS).2
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (localizationAtPrimeEquivInterOverring D hMS)

/-- If $D$ is an almost Dedekind domain and $\mathrm{Crit}^\alpha(D)$ satisfies extension and
contraction along $D \to T_\alpha(D)$, then $T_\alpha(D)$ is an almost Dedekind domain. -/
theorem IsAlmostDedekindDomain.spOverring (hD : IsAlmostDedekindDomain D) (α : Ordinal.{u})
    (h_ext : ∀ M ∈ critIter D α,
      map (toInterOverring D (critIter D α)) M ∈ maxSpectrum ↥(Ideal.spOverring D α))
    (h_con : ∀ Q ∈ maxSpectrum ↥(Ideal.spOverring D α),
      comap (toInterOverring D (critIter D α)) Q ∈ critIter D α) :
    IsAlmostDedekindDomain ↥(Ideal.spOverring D α) :=
  hD.interOverring (critIter_subset_maxSpectrum D α) h_ext h_con
end OverringDotNotation

section Witnesses
open Ideal IsLocalRing

/-- The rational field $\mathbb{Q}$ has SP-rank $0$. -/
theorem Rat.hasSPRank_zero : HasSPRank ℚ 0 := (hasSPRank_zero_iff_isField ℚ).mpr (Field.toIsField ℚ)

/-- The SP-rank invariant of $\mathbb{Q}$ equals $0$. -/
theorem Rat.spRank_eq_zero : spRank ℚ = 0 := Rat.hasSPRank_zero.spRank_eq

/-- The ring of integers $\mathbb{Z}$ does not have SP-rank $0$. -/
theorem Int.not_hasSPRank_zero : ¬ HasSPRank ℤ 0 :=
  (hasSPRank_zero_iff_isField ℤ).not.mpr Int.not_isField

/-- The ring of integers $\mathbb{Z}$ has SP-rank $1$. -/
theorem Int.hasSPRank_one : HasSPRank ℤ 1 :=
  hasSPRank_one_of_isPrincipalIdealRing ℤ Int.not_isField

/-- The SP-rank invariant of $\mathbb{Z}$ equals $1$. -/
theorem Int.spRank_eq_one : spRank ℤ = 1 := Int.hasSPRank_one.spRank_eq

/-- There exists an integral domain with SP-rank $1$. -/
theorem exists_nontrivial_hasSPRank :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R), HasSPRank R 1 :=
  ⟨ℤ, inferInstance, inferInstance, Int.hasSPRank_one⟩

/-- There exists an integral domain that does not have SP-rank $0$. -/
theorem exists_nontrivial_not_hasSPRank :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R), ¬ HasSPRank R 0 :=
  ⟨ℤ, inferInstance, inferInstance, Int.not_hasSPRank_zero⟩

/-- There exists an integral domain whose critical derived sequence never reaches $\emptyset$, so
it does not have SP-rank $\alpha$ for any ordinal $\alpha$. -/
theorem exists_nontrivial_forall_not_hasSPRank :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R), ∀ α : Ordinal.{0}, ¬ HasSPRank R α := by
  obtain ⟨R, _, _, _, _, _, _, homega⟩ := exists_valuationRing_criticalMaximalRad_and_omegaCritical
  have hcrit : maximalIdeal R ∈ critSpectrum R :=
    (nCritSpectrum_one_eq_critSpectrum R).subset (omegaCritSpectrum_subset_nCritSpectrum 1 homega)
  have heq : critSpectrum R = maxSpectrum R := Set.Subset.antisymm (fun _ h ↦ h.1)
    fun M hM ↦ (eq_maximalIdeal hM.1).symm ▸ hcrit
  refine ⟨R, inferInstance, inferInstance, fun α hα ↦ ?_⟩
  have hmem : maximalIdeal R ∈ critIter R α := by
    rw [critIter_eq_maxSpectrum_of_critSpectrum_eq R heq α]; exact hcrit.1
  exact Set.eq_empty_iff_forall_notMem.mp hα.1 (maximalIdeal R) hmem
end Witnesses

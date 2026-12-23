# Selected Lean declarations

These excerpts show the statements in their original notation. The complete files contain the surrounding namespaces, variables and proofs.

## point_four

[JointProfiles.lean, line 25300](JointProfiles.lean#L25300)

```lean
theorem point_four (I : Bands ι) (F : Series) (θ : Option ℝ) (b : ι → ℕ)
    (hy : Tendsto F.y atTop atTop)
    (hb : ∀ᶠ k in atTop, (F.y k)^2 ≤ F.x k ∧ F.x k / (log (F.y k))^10 ≤ F.h k)
    (hs : Tendsto (fun k => F.h k / F.x k) atTop (nhds 0))
    (ht : match θ with
      | some T => Tendsto (fun k => F.x k / (F.y k)^2) atTop (nhds T)
      | none => Tendsto (fun k => F.x k / (F.y k)^2) atTop atTop)
    (hn : b ≠ 0) :
    ((Profiles.admissible I θ b ↔ positiveOrder F (actual I F b)) ∧
    (¬ Profiles.admissible I θ b ↔ negligible F (actual I F b))) ∧
    negligible F (outsiders I F θ)
```

## total

[JointProfiles.lean, line 25244](JointProfiles.lean#L25244)

```lean
theorem total [Nonempty ι] (I : Bands ι) (H : Regime F) (h : Aspect F θ) :
    positiveOrder F (Profiles.hits I F)
```

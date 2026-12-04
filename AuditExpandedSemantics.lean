import MLEST.FinalExpandedSoundness

open MLEST.Reference.FinalExpanded MLEST.Reference.FinalArithmetic

-- S1. Substitution, guarded arithmetic quantifiers, and two-sorted flattening.
#print axioms plug_correct
#print axioms Reading.sentence_correct
#print axioms flatten_correct

-- S2. The exact composition table and the named arithmetic graphs.
#print axioms tableLaw_correct
#print axioms nativeGraphLaw_correct
#print axioms nativeRecord_names

-- S3. Fixed-container comprehension and transfer of the complete law set.
#print axioms fixedLaw_correct
#print axioms allLaws_low
#print axioms allLaws_valid
#print axioms allLaws_decode

-- S4. All the model requirements on one carrier.
#print axioms expanded_model_with_categories

-- S5. First-natural PA and the represented-subset Z2 schemes.
#print axioms pa_of_laws
#print axioms z2_of_laws

-- S6. Transitive assumptions. See check-expanded-semantics.sh for source identity.
#print axioms expanded_model_exists

-- S7. Model satisfaction and soundness of the declared calculus.
#print axioms expanded_reference_model
#print axioms Logic.derives_sound
#print axioms expanded_reference_consistent

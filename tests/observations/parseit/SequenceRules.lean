-- SPDX-License-Identifier: AGPL-3.0-only
import Sequence
import Sinter.Core.ObservationSpine
import Sinter.Elab.ObservationAuto

/-! Reduce terminal sequence observations to character prefix tests.
    Push the answer into the continuation so payload folds can consume
    the original producer directly. -/
register_observation_laws [ParseLaws.parseChoice, ParseLaws.cancelPrefix,
  List.isPrefixOf_cons_cons, List.isPrefixOf_nil_left, Bool.and_true, ParseLaws.handle,
  List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map,
  Sinter.Core.Observation.Spine.foldRange]
register_observation_laws [ParseLaws.parseOne, ParseLaws.cancelPrefix]

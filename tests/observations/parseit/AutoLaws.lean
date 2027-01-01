-- SPDX-License-Identifier: AGPL-3.0-only
import Fusion
import Sinter.Elab.ObservationAuto

/-! Finite observation rules for shared-prefix character parsers.
    These equations quantify over the parser, tokens, and input.
    The optimizer must still check the link to each concrete client. -/

register_observation_laws [ParseLaws.parse_after, ParseLaws.token_view]

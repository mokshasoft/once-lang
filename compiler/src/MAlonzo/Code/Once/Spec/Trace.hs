{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.Spec.Trace where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.Spec.Delay
import qualified MAlonzo.Code.Once.Spec.Signature

-- Once.Spec.Trace.End
d_End_8 a0 = ()
data T_End_8 = C_returned_12 AgdaAny | C_halted_14 | C_exhausted_16
-- Once.Spec.Trace.Tr
d_Tr_20 a0 = ()
data T_Tr_20
  = C_constructor_28 MAlonzo.Code.Once.Spec.Delay.T_Delay_8
-- Once.Spec.Trace.Tr.next
d_next_26 :: T_Tr_20 -> MAlonzo.Code.Once.Spec.Delay.T_Delay_8
d_next_26 v0
  = case coe v0 of
      C_constructor_28 v1 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.Trace.EndRel
d_EndRel_36 a0 a1 a2 a3 a4 = ()
data T_EndRel_36
  = C_returned'8776'_48 AgdaAny | C_halted'8776'_50 |
    C_exhausted'8776'_52
-- Once.Spec.Trace.StepRel
d_StepRel_58 ::
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  (T_Tr_20 -> T_Tr_20 -> ()) ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> ()
d_StepRel_58 = erased
-- Once.Spec.Trace._≈ᵗ⟨_⟩_
d__'8776''7511''10216'_'10217'__98 a0 a1 a2 a3 a4 = ()
data T__'8776''7511''10216'_'10217'__98
  = C_constructor_122 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
-- Once.Spec.Trace._≈ᵗ⟨_⟩_.same
d_same_120 ::
  T__'8776''7511''10216'_'10217'__98 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_same_120 v0
  = case coe v0 of
      C_constructor_122 v1 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.Trace._⊑ᵗ⟨_⟩_
d__'8849''7511''10216'_'10217'__132 a0 a1 a2 a3 = ()
data T__'8849''7511''10216'_'10217'__132
  = C_constructor_182 (MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
                       MAlonzo.Code.Once.Spec.Delay.T__'8659'__30 ->
                       MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
                      (MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
                       MAlonzo.Code.Once.Spec.Delay.T__'8659'__30 ->
                       MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
-- Once.Spec.Trace._⊑ᵗ⟨_⟩_.sound
d_sound_170 ::
  T__'8849''7511''10216'_'10217'__132 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Once.Spec.Delay.T__'8659'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_sound_170 v0
  = case coe v0 of
      C_constructor_182 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.Trace._⊑ᵗ⟨_⟩_.complete
d_complete_180 ::
  T__'8849''7511''10216'_'10217'__132 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Once.Spec.Delay.T__'8659'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_complete_180 v0
  = case coe v0 of
      C_constructor_182 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.Trace.Calls
d_Calls_186 a0 a1 a2 = ()
data T_Calls_186
  = C_none_192 |
    C_call_202 T_Tr_20 MAlonzo.Code.Once.Spec.Delay.T__'8659'__30
               T_Calls_186
-- Once.Spec.Trace.Ends
d_Ends_206 a0 a1 a2 = ()
data T_Ends_206
  = C_ends'45'now_214 MAlonzo.Code.Once.Spec.Delay.T__'8659'__30 |
    C_ends'45'after_224 MAlonzo.Code.Once.Spec.Signature.T_Event_246
                        T_Tr_20 MAlonzo.Code.Once.Spec.Delay.T__'8659'__30 T_Ends_206

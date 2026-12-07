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

module MAlonzo.Code.Once.CCC.FrameSemantics where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.IR.Semantics.Trace
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Float.Dyadic
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.CCC.FrameSemantics.FrameSemantics
d_FrameSemantics_6 = ()
data T_FrameSemantics_6
  = C_constructor_196 (AgdaAny ->
                       AgdaAny -> MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20)
                      (AgdaAny -> Integer) (AgdaAny -> Integer -> Integer)
                      (AgdaAny -> Integer -> AgdaAny) Integer
                      MAlonzo.Code.Data.Nat.Base.T__'8804'__22 Integer
                      (MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool)
                      MAlonzo.Code.Once.Spec.Float.Dyadic.T_FloatFormat_30
                      MAlonzo.Code.Once.IR.Semantics.Trace.T_Interp_184
                      (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                      (AgdaAny -> AgdaAny -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
                      (AgdaAny ->
                       Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> AgdaAny)
                      (AgdaAny -> AgdaAny -> Integer -> AgdaAny -> AgdaAny)
-- Once.CCC.FrameSemantics.FrameSemantics.Frame
d_Frame_102 :: T_FrameSemantics_6 -> ()
d_Frame_102 = erased
-- Once.CCC.FrameSemantics.FrameSemantics._≟F_
d__'8799'F__104 ::
  T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d__'8799'F__104 v0
  = case coe v0 of
      C_constructor_196 v2 v3 v4 v7 v8 v9 v10 v11 v14 v15 v17 v19 v20 v21
        -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.frame-base
d_frame'45'base_106 :: T_FrameSemantics_6 -> AgdaAny -> Integer
d_frame'45'base_106 v0
  = case coe v0 of
      C_constructor_196 v2 v3 v4 v7 v8 v9 v10 v11 v14 v15 v17 v19 v20 v21
        -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.slot-addr
d_slot'45'addr_108 ::
  T_FrameSemantics_6 -> AgdaAny -> Integer -> Integer
d_slot'45'addr_108 v0
  = case coe v0 of
      C_constructor_196 v2 v3 v4 v7 v8 v9 v10 v11 v14 v15 v17 v19 v20 v21
        -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.slot-zero-at-base
d_slot'45'zero'45'at'45'base_112 ::
  T_FrameSemantics_6 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_slot'45'zero'45'at'45'base_112 = erased
-- Once.CCC.FrameSemantics.FrameSemantics.slot-injective
d_slot'45'injective_120 ::
  T_FrameSemantics_6 ->
  AgdaAny ->
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_slot'45'injective_120 = erased
-- Once.CCC.FrameSemantics.FrameSemantics.shift-frame
d_shift'45'frame_122 ::
  T_FrameSemantics_6 -> AgdaAny -> Integer -> AgdaAny
d_shift'45'frame_122 v0
  = case coe v0 of
      C_constructor_196 v2 v3 v4 v7 v8 v9 v10 v11 v14 v15 v17 v19 v20 v21
        -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.frame-word
d_frame'45'word_124 :: T_FrameSemantics_6 -> Integer
d_frame'45'word_124 v0
  = case coe v0 of
      C_constructor_196 v2 v3 v4 v7 v8 v9 v10 v11 v14 v15 v17 v19 v20 v21
        -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.frame-word-pos
d_frame'45'word'45'pos_126 ::
  T_FrameSemantics_6 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_frame'45'word'45'pos_126 v0
  = case coe v0 of
      C_constructor_196 v2 v3 v4 v7 v8 v9 v10 v11 v14 v15 v17 v19 v20 v21
        -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.fs-gp
d_fs'45'gp_128 :: T_FrameSemantics_6 -> Integer
d_fs'45'gp_128 v0
  = case coe v0 of
      C_constructor_196 v2 v3 v4 v7 v8 v9 v10 v11 v14 v15 v17 v19 v20 v21
        -> coe v10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.fs-rsig
d_fs'45'rsig_134 ::
  T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_fs'45'rsig_134 v0
  = case coe v0 of
      C_constructor_196 v2 v3 v4 v7 v8 v9 v10 v11 v14 v15 v17 v19 v20 v21
        -> coe v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.slot-addr-linear
d_slot'45'addr'45'linear_140 ::
  T_FrameSemantics_6 ->
  AgdaAny ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_slot'45'addr'45'linear_140 = erased
-- Once.CCC.FrameSemantics.FrameSemantics.shift-base
d_shift'45'base_146 ::
  T_FrameSemantics_6 ->
  AgdaAny ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_shift'45'base_146 = erased
-- Once.CCC.FrameSemantics.FrameSemantics.float-format
d_float'45'format_148 ::
  T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Float.Dyadic.T_FloatFormat_30
d_float'45'format_148 v0
  = case coe v0 of
      C_constructor_196 v2 v3 v4 v7 v8 v9 v10 v11 v14 v15 v17 v19 v20 v21
        -> coe v14
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.fs-interp
d_fs'45'interp_150 ::
  T_FrameSemantics_6 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_Interp_184
d_fs'45'interp_150 v0
  = case coe v0 of
      C_constructor_196 v2 v3 v4 v7 v8 v9 v10 v11 v14 v15 v17 v19 v20 v21
        -> coe v15
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics._≺_
d__'8826'__152 :: T_FrameSemantics_6 -> AgdaAny -> AgdaAny -> ()
d__'8826'__152 = erased
-- Once.CCC.FrameSemantics.FrameSemantics.≺-trans
d_'8826''45'trans_160 ::
  T_FrameSemantics_6 ->
  AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_'8826''45'trans_160 v0
  = case coe v0 of
      C_constructor_196 v2 v3 v4 v7 v8 v9 v10 v11 v14 v15 v17 v19 v20 v21
        -> coe v17
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.≺-irrefl
d_'8826''45'irrefl_164 ::
  T_FrameSemantics_6 ->
  AgdaAny -> AgdaAny -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_'8826''45'irrefl_164 = erased
-- Once.CCC.FrameSemantics.FrameSemantics.≺-compare
d_'8826''45'compare_170 ::
  T_FrameSemantics_6 ->
  AgdaAny -> AgdaAny -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_'8826''45'compare_170 v0
  = case coe v0 of
      C_constructor_196 v2 v3 v4 v7 v8 v9 v10 v11 v14 v15 v17 v19 v20 v21
        -> coe v19
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.shift-≺
d_shift'45''8826'_176 ::
  T_FrameSemantics_6 ->
  AgdaAny ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> AgdaAny
d_shift'45''8826'_176 v0
  = case coe v0 of
      C_constructor_196 v2 v3 v4 v7 v8 v9 v10 v11 v14 v15 v17 v19 v20 v21
        -> coe v20
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.shift-below
d_shift'45'below_184 ::
  T_FrameSemantics_6 ->
  AgdaAny -> AgdaAny -> Integer -> AgdaAny -> AgdaAny
d_shift'45'below_184 v0
  = case coe v0 of
      C_constructor_196 v2 v3 v4 v7 v8 v9 v10 v11 v14 v15 v17 v19 v20 v21
        -> coe v21
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.frame-disjoint-bounded
d_frame'45'disjoint'45'bounded_194 ::
  T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_frame'45'disjoint'45'bounded_194 = erased
-- Once.CCC.FrameSemantics.fs-ffi
d_fs'45'ffi_198 ::
  T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6
d_fs'45'ffi_198 v0
  = coe
      MAlonzo.Code.Once.IR.Semantics.Trace.d_pureHalf_264
      (coe d_fs'45'interp_150 (coe v0))
-- Once.CCC.FrameSemantics.fs-numerics
d_fs'45'numerics_202 ::
  T_FrameSemantics_6 -> MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6
d_fs'45'numerics_202 v0
  = coe
      MAlonzo.Code.Once.Spec.Numerics.C_mkTargetNum_20
      (coe
         mulInt (coe (8 :: Integer)) (coe d_frame'45'word_124 (coe v0)))
      (coe d_float'45'format_148 (coe v0))
      (coe d_bits'45'pos_210 (coe v0))
-- Once.CCC.FrameSemantics._.bits-pos
d_bits'45'pos_210 ::
  T_FrameSemantics_6 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_bits'45'pos_210 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'42''45'mono'45''8804'_4214
      (coe (8 :: Integer)) (coe d_frame'45'word_124 (coe v0))
      (coe
         MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
         (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
      (coe d_frame'45'word'45'pos_126 (coe v0))

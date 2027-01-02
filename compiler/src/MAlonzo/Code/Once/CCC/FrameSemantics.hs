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
  = C_constructor_228 (AgdaAny ->
                       AgdaAny -> MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20)
                      (AgdaAny -> Integer) (AgdaAny -> Integer -> Integer)
                      (AgdaAny -> Integer -> AgdaAny) Integer
                      MAlonzo.Code.Data.Nat.Base.T__'8804'__22 Integer Integer Integer
                      (MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
                       (Integer -> Maybe Integer) -> Bool)
                      (MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
                       (Integer -> Maybe Integer) -> Bool)
                      Bool Bool MAlonzo.Code.Once.Spec.Float.Dyadic.T_FloatFormat_30
                      MAlonzo.Code.Once.IR.Semantics.Trace.T_Interp_184
                      (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer)
                      (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                      (AgdaAny -> AgdaAny -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
                      (AgdaAny ->
                       Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> AgdaAny)
                      (AgdaAny -> AgdaAny -> Integer -> AgdaAny -> AgdaAny)
-- Once.CCC.FrameSemantics.FrameSemantics.Frame
d_Frame_118 :: T_FrameSemantics_6 -> ()
d_Frame_118 = erased
-- Once.CCC.FrameSemantics.FrameSemantics._≟F_
d__'8799'F__120 ::
  T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d__'8799'F__120 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.frame-base
d_frame'45'base_122 :: T_FrameSemantics_6 -> AgdaAny -> Integer
d_frame'45'base_122 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.slot-addr
d_slot'45'addr_124 ::
  T_FrameSemantics_6 -> AgdaAny -> Integer -> Integer
d_slot'45'addr_124 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.slot-zero-at-base
d_slot'45'zero'45'at'45'base_128 ::
  T_FrameSemantics_6 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_slot'45'zero'45'at'45'base_128 = erased
-- Once.CCC.FrameSemantics.FrameSemantics.slot-injective
d_slot'45'injective_136 ::
  T_FrameSemantics_6 ->
  AgdaAny ->
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_slot'45'injective_136 = erased
-- Once.CCC.FrameSemantics.FrameSemantics.shift-frame
d_shift'45'frame_138 ::
  T_FrameSemantics_6 -> AgdaAny -> Integer -> AgdaAny
d_shift'45'frame_138 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.frame-word
d_frame'45'word_140 :: T_FrameSemantics_6 -> Integer
d_frame'45'word_140 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.frame-word-pos
d_frame'45'word'45'pos_142 ::
  T_FrameSemantics_6 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_frame'45'word'45'pos_142 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.frame-align
d_frame'45'align_144 :: T_FrameSemantics_6 -> Integer
d_frame'45'align_144 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.fs-gp
d_fs'45'gp_146 :: T_FrameSemantics_6 -> Integer
d_fs'45'gp_146 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.fs-sclob
d_fs'45'sclob_148 :: T_FrameSemantics_6 -> Integer
d_fs'45'sclob_148 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.fs-rsig
d_fs'45'rsig_154 ::
  T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  (Integer -> Maybe Integer) -> Bool
d_fs'45'rsig_154 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v13
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.fs-rkill
d_fs'45'rkill_160 ::
  T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  (Integer -> Maybe Integer) -> Bool
d_fs'45'rkill_160 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v14
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.fs-memop
d_fs'45'memop_162 :: T_FrameSemantics_6 -> Bool
d_fs'45'memop_162 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v15
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.fs-immop
d_fs'45'immop_164 :: T_FrameSemantics_6 -> Bool
d_fs'45'immop_164 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.slot-addr-linear
d_slot'45'addr'45'linear_170 ::
  T_FrameSemantics_6 ->
  AgdaAny ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_slot'45'addr'45'linear_170 = erased
-- Once.CCC.FrameSemantics.FrameSemantics.shift-base
d_shift'45'base_176 ::
  T_FrameSemantics_6 ->
  AgdaAny ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_shift'45'base_176 = erased
-- Once.CCC.FrameSemantics.FrameSemantics.float-format
d_float'45'format_178 ::
  T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Float.Dyadic.T_FloatFormat_30
d_float'45'format_178 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v19
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.fs-interp
d_fs'45'interp_180 ::
  T_FrameSemantics_6 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_Interp_184
d_fs'45'interp_180 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v20
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.fs-rooms
d_fs'45'rooms_182 ::
  T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer
d_fs'45'rooms_182 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v21
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics._≺_
d__'8826'__184 :: T_FrameSemantics_6 -> AgdaAny -> AgdaAny -> ()
d__'8826'__184 = erased
-- Once.CCC.FrameSemantics.FrameSemantics.≺-trans
d_'8826''45'trans_192 ::
  T_FrameSemantics_6 ->
  AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_'8826''45'trans_192 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v23
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.≺-irrefl
d_'8826''45'irrefl_196 ::
  T_FrameSemantics_6 ->
  AgdaAny -> AgdaAny -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_'8826''45'irrefl_196 = erased
-- Once.CCC.FrameSemantics.FrameSemantics.≺-compare
d_'8826''45'compare_202 ::
  T_FrameSemantics_6 ->
  AgdaAny -> AgdaAny -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_'8826''45'compare_202 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v25
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.shift-≺
d_shift'45''8826'_208 ::
  T_FrameSemantics_6 ->
  AgdaAny ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> AgdaAny
d_shift'45''8826'_208 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v26
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.shift-below
d_shift'45'below_216 ::
  T_FrameSemantics_6 ->
  AgdaAny -> AgdaAny -> Integer -> AgdaAny -> AgdaAny
d_shift'45'below_216 v0
  = case coe v0 of
      C_constructor_228 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v19 v20 v21 v23 v25 v26 v27
        -> coe v27
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.FrameSemantics.FrameSemantics.frame-disjoint-bounded
d_frame'45'disjoint'45'bounded_226 ::
  T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_frame'45'disjoint'45'bounded_226 = erased
-- Once.CCC.FrameSemantics.fs-ffi
d_fs'45'ffi_230 ::
  T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6
d_fs'45'ffi_230 v0
  = coe
      MAlonzo.Code.Once.IR.Semantics.Trace.d_pureHalf_264
      (coe d_fs'45'interp_180 (coe v0))
-- Once.CCC.FrameSemantics.fs-numerics
d_fs'45'numerics_234 ::
  T_FrameSemantics_6 -> MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6
d_fs'45'numerics_234 v0
  = coe
      MAlonzo.Code.Once.Spec.Numerics.C_mkTargetNum_20
      (coe
         mulInt (coe (8 :: Integer)) (coe d_frame'45'word_140 (coe v0)))
      (coe d_float'45'format_178 (coe v0))
      (coe d_bits'45'pos_242 (coe v0))
-- Once.CCC.FrameSemantics._.bits-pos
d_bits'45'pos_242 ::
  T_FrameSemantics_6 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_bits'45'pos_242 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'42''45'mono'45''8804'_4214
      (coe (8 :: Integer)) (coe d_frame'45'word_140 (coe v0))
      (coe
         MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
         (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
      (coe d_frame'45'word'45'pos_142 (coe v0))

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

module MAlonzo.Code.Once.LinCore.VCode.Compile.ChainFree where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.ChainFree._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.ChainFree._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.ChainFree._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.ChainFree._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.ChainFree._.VBlock.body
d_body_236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_body_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VBlock.params
d_params_238 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 -> [AgdaAny]
d_params_238 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.blocks
d_blocks_254 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198]
d_blocks_254 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.entry
d_entry_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_entry_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.frame
d_frame_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> Integer
d_frame_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_232 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.name
d_name_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_230 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.params
d_params_262 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> [AgdaAny]
d_params_262 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.retw
d_retw_264 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> Integer
d_retw_264 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_240 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree.freesK
d_freesK_324 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_freesK_324 ~v0 v1 = du_freesK_324 v1
du_freesK_324 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_freesK_324 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v1 v2
        -> let v3 = coe du_freesK_324 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v4 v5
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v5))
                       (coe du_freesK_324 (coe v2))
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.badK
d_badK_352 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool
d_badK_352 ~v0 v1 = du_badK_352 v1
du_badK_352 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool
du_badK_352 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v1 v2
        -> let v3 = coe du_badK_352 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v4 v5
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v4 v5 v6
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v4 v5 v6 v7
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v4 v5 v6
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.loadOf
d_loadOf_406 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Maybe Integer
d_loadOf_406 ~v0 v1 v2 = du_loadOf_406 v1 v2
du_loadOf_406 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Maybe Integer
du_loadOf_406 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v2 v3
        -> let v4 = coe du_loadOf_406 (coe v0) (coe v3) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v5 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe eqInt (coe v6) (coe v0))
                          (coe
                             eqInt (coe v7)
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3710)))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                       (coe du_loadOf_406 (coe v0) (coe v3))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v2 v3 v4 v5 v6
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.jmpOf
d_jmpOf_448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_jmpOf_448 ~v0 v1 = du_jmpOf_448 v1
du_jmpOf_448 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_jmpOf_448 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v1 v2
        -> coe du_jmpOf_448 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.Br
d_Br_470 a0 = ()
data T_Br_470
  = C_br_472 Integer Integer [Integer] Integer [Integer]
-- Once.LinCore.VCode.Compile.ChainFree.brtOf
d_brtOf_474 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  Maybe T_Br_470
d_brtOf_474 ~v0 v1 = du_brtOf_474 v1
du_brtOf_474 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  Maybe T_Br_470
du_brtOf_474 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v1 v2
        -> coe du_brtOf_474 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_br_472 (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.argAt
d_argAt_496 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer -> Maybe Integer
d_argAt_496 ~v0 v1 v2 v3 = du_argAt_496 v1 v2 v3
du_argAt_496 :: [Integer] -> [Integer] -> Integer -> Maybe Integer
du_argAt_496 v0 v1 v2
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v3) (coe v2))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe du_argAt_496 (coe v4) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.refsC
d_refsC_518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
d_refsC_518 ~v0 v1 = du_refsC_518 v1
du_refsC_518 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
du_refsC_518 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v1 v2
        -> coe du_refsC_518 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.countL
d_countL_540 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Integer
d_countL_540 ~v0 v1 v2 = du_countL_540 v1 v2
du_countL_540 :: Integer -> [Integer] -> Integer
du_countL_540 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v2))
             (coe
                addInt (coe (1 :: Integer)) (coe du_countL_540 (coe v0) (coe v3)))
             (coe du_countL_540 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.refsTo
d_refsTo_550 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] -> Integer
d_refsTo_550 ~v0 v1 v2 v3 = du_refsTo_550 v1 v2 v3
du_refsTo_550 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] -> Integer
du_refsTo_550 v0 v1 v2
  = coe
      du_countL_540 (coe v0)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe du_refsC_518 (coe v1))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v3 ->
                  coe
                    du_refsC_518
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v3))))
            (coe v2)))
-- Once.LinCore.VCode.Compile.ChainFree.preI
d_preI_560 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_preI_560 ~v0 v1 v2 = du_preI_560 v1 v2
du_preI_560 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
du_preI_560 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 (coe v2)
             (coe du_preI_560 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.redir
d_redir_570 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_redir_570 ~v0 v1 v2 = du_redir_570 v1 v2
du_redir_570 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
du_redir_570 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 (coe v2)
             (coe du_redir_570 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 (coe v2) (coe v0)
             (coe v4) (coe v5) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.updAt
d_updAt_602 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198]
d_updAt_602 ~v0 v1 v2 v3 = du_updAt_602 v1 v2 v3
du_updAt_602 ::
  Integer ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198]
du_updAt_602 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> case coe v0 of
             0 -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1 v3) (coe v4)
             _ -> let v5 = subInt (coe v0) (coe (1 :: Integer)) in
                  coe
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                       (coe du_updAt_602 (coe v5) (coe v1) (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.onBody
d_onBody_622 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198
d_onBody_622 ~v0 v1 v2 = du_onBody_622 v1 v2
du_onBody_622 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198
du_onBody_622 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_210
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206 (coe v1))
      (coe
         v0 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v1)))
-- Once.LinCore.VCode.Compile.ChainFree.keepL
d_keepL_628 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_keepL_628 ~v0 v1 v2 v3 = du_keepL_628 v1 v2 v3
du_keepL_628 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
du_keepL_628 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v3 v4
        -> let v5
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 (coe v3)
                     (coe du_keepL_628 (coe v0) (coe v1) (coe v4)) in
           coe
             (case coe v3 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe eqInt (coe v6) (coe v1))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v0) (coe v1))
                          (coe du_keepL_628 (coe v0) (coe v1) (coe v4)))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 (coe v3)
                          (coe du_keepL_628 (coe v0) (coe v1) (coe v4)))
                _ -> coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v3 v4 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v3 v4 v5 v6 v7
        -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v3 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.sinkI
d_sinkI_680 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_sinkI_680 ~v0 v1 v2 v3 = du_sinkI_680 v1 v2 v3
du_sinkI_680 ::
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_sinkI_680 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_specT_1392
         (coe v2))
      (coe
         MAlonzo.Code.Data.Bool.Base.d_not_22
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8744'__30
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v0
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_338
                  (coe v2)))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8744'__30
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v0
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_340
                     (coe v2)))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v1
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_340
                     (coe v2))))))
-- Once.LinCore.VCode.Compile.ChainFree.sinkL
d_sinkL_688 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_sinkL_688 ~v0 v1 v2 v3 v4 = du_sinkL_688 v1 v2 v3 v4
du_sinkL_688 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
du_sinkL_688 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v1)
                 (coe v2))
              (coe v3) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v5 v6
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_sinkI_680 (coe v0) (coe v1) (coe v5))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 (coe v5)
                   (coe du_sinkL_688 (coe v0) (coe v1) (coe v2) (coe v6)))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v1)
                      (coe v2))
                   (coe v3))
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.ChainFree.sinkLs
d_sinkLs_708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_sinkLs_708 ~v0 v1 = du_sinkLs_708 v1
du_sinkLs_708 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
du_sinkLs_708 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v1 v2
        -> let v3
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 (coe v1)
                     (coe du_sinkLs_708 (coe v2)) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v4 v5 v6
                  -> coe
                       du_sinkL_688 (coe v4) (coe v5) (coe v6)
                       (coe du_sinkLs_708 (coe v2))
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v1 v2 -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v1 v2 v3 v4 v5
        -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v1 -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.atEnd
d_atEnd_738 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_atEnd_738 ~v0 v1 v2 = du_atEnd_738 v1 v2
du_atEnd_738 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
du_atEnd_738 v0 v1
  = let v2 = coe du_preI_560 (coe v0) (coe v1) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v3 v4
           -> coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 (coe v3)
                (coe du_atEnd_738 (coe v0) (coe v4))
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.ChainFree.Way
d_Way_750 a0 = ()
data T_Way_750 = C_entryW_752 | C_blockW_754 Integer
-- Once.LinCore.VCode.Compile.ChainFree.atWay
d_atWay_756 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Way_750 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_atWay_756 ~v0 v1 = du_atWay_756 v1
du_atWay_756 ::
  T_Way_750 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
du_atWay_756 v0
  = case coe v0 of
      C_entryW_752
        -> coe
             (\ v1 v2 ->
                coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_242
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_230 (coe v2))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_232 (coe v2))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v2))
                  (coe
                     v1 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v2)))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v2))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_240 (coe v2)))
      C_blockW_754 v1
        -> coe
             (\ v2 v3 ->
                coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_242
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_230 (coe v3))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_232 (coe v3))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v3))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v3))
                  (coe
                     du_updAt_602 (coe v1) (coe du_onBody_622 (coe v2))
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v3)))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_240 (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.rewrite′
d_rewrite'8242'_768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  T_Way_750 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_rewrite'8242'_768 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_rewrite'8242'_768 v1 v2 v3 v4 v5 v6 v7
du_rewrite'8242'_768 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  T_Way_750 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
du_rewrite'8242'_768 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_atWay_756 v1
      (coe
         du_atEnd_738
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
               (coe
                  addInt (coe (1 :: Integer))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1978
                     (coe v0)))
               (coe v4))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_242
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_230 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_232 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v0))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               du_updAt_602 (coe v3)
               (coe
                  du_onBody_622
                  (coe
                     du_redir_570
                     (coe
                        MAlonzo.Code.Data.List.Base.du_length_268
                        (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v0)))))
               (coe
                  du_updAt_602 (coe v2)
                  (coe
                     du_onBody_622
                     (coe
                        (\ v7 ->
                           coe
                             du_sinkLs_708
                             (coe
                                du_keepL_628
                                (coe
                                   addInt (coe (2 :: Integer))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1978
                                      (coe v0)))
                                (coe v4) (coe v7)))))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v0))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_210
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130
                        (coe
                           addInt (coe (1 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1978
                              (coe v0)))
                        (coe
                           addInt (coe (2 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1978
                              (coe v0)))
                        (coe v5))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 (coe v6)
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_240 (coe v0)))
-- Once.LinCore.VCode.Compile.ChainFree.passes
d_passes_796 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Maybe Integer -> Bool
d_passes_796 ~v0 v1 v2 = du_passes_796 v1 v2
du_passes_796 :: Integer -> Maybe Integer -> Bool
du_passes_796 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe eqInt (coe v2) (coe v0)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.wayOK
d_wayOK_804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer -> Integer -> [Integer] -> Maybe T_Br_470 -> Bool
d_wayOK_804 ~v0 v1 v2 v3 v4 v5 = du_wayOK_804 v1 v2 v3 v4 v5
du_wayOK_804 ::
  Integer ->
  Integer -> Integer -> [Integer] -> Maybe T_Br_470 -> Bool
du_wayOK_804 v0 v1 v2 v3 v4
  = let v5 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v4 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
           -> case coe v6 of
                C_br_472 v7 v8 v9 v10 v11
                  -> case coe v9 of
                       []
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                              (coe eqInt (coe v7) (coe v0))
                              (coe
                                 MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                 (coe eqInt (coe v8) (coe v1))
                                 (coe
                                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                    (coe eqInt (coe v10) (coe v2))
                                    (coe
                                       du_passes_796 (coe v0)
                                       (coe du_argAt_496 (coe v3) (coe v11) (coe v0)))))
                       _ -> coe v5
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.ChainFree.wayIn
d_wayIn_832 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Maybe T_Way_750
d_wayIn_832 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_wayIn_832 v1 v2 v3 v4 v5 v6 v7
du_wayIn_832 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Maybe T_Way_750
du_wayIn_832 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v7 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Data.Bool.Base.d_not_22 (coe eqInt (coe v5) (coe v0)))
                (coe
                   du_wayOK_804 (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe
                      du_brtOf_474
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v7)))))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe C_blockW_754 (coe v5)))
             (coe
                du_wayIn_832 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe addInt (coe (1 :: Integer)) (coe v5)) (coe v8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.way
d_way_862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  Integer -> Integer -> Integer -> [Integer] -> Maybe T_Way_750
d_way_862 ~v0 v1 v2 v3 v4 v5 v6 = du_way_862 v1 v2 v3 v4 v5 v6
du_way_862 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  Integer -> Integer -> Integer -> [Integer] -> Maybe T_Way_750
du_way_862 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_wayOK_804 (coe v2) (coe v3) (coe v4) (coe v5)
         (coe
            du_brtOf_474
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v0))))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_entryW_752))
      (coe
         du_wayIn_832 (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v0)))
-- Once.LinCore.VCode.Compile.ChainFree.rewriteW
d_rewriteW_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe T_Way_750 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_rewriteW_876 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_rewriteW_876 v1 v2 v3 v4 v5 v6 v7
du_rewriteW_876 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe T_Way_750 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
du_rewriteW_876 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                du_rewrite'8242'_768 (coe v0) (coe v7) (coe v1) (coe v2) (coe v3)
                (coe v4) (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.psOf
d_psOf_904 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  [Integer]
d_psOf_904 ~v0 v1 = du_psOf_904 v1
du_psOf_904 ::
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  [Integer]
du_psOf_904 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206 (coe v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.hdr
d_hdr_908 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_hdr_908 ~v0 v1 v2 v3 v4 v5 v6 v7 v8
  = du_hdr_908 v1 v2 v3 v4 v5 v6 v7 v8
du_hdr_908 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
du_hdr_908 v0 v1 v2 v3 v4 v5 v6 v7
  = let v8 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v7 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v9 v10 v11 v12 v13
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      du_wayOK_804 (coe v3) (coe v5) (coe v0) (coe v6)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe C_br_472 (coe v9) (coe v10) (coe v11) (coe v12) (coe v13))))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe
                         eqInt
                         (coe
                            du_refsTo_550 (coe v1)
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v2))
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v2)))
                         (coe (1 :: Integer)))
                      (coe
                         eqInt
                         (coe
                            du_refsTo_550 (coe v0)
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v2))
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v2)))
                         (coe (2 :: Integer)))))
                (coe
                   du_rewriteW_876 (coe v2) (coe v0) (coe v1) (coe v3) (coe v4)
                   (coe v5)
                   (coe
                      du_way_862 (coe v2) (coe v1) (coe v3) (coe v5) (coe v0) (coe v6)))
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         _ -> coe v8)
-- Once.LinCore.VCode.Compile.ChainFree.hdrX
d_hdrX_950 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_hdrX_950 ~v0 v1 v2 v3 v4 v5 ~v6 v7
  = du_hdrX_950 v1 v2 v3 v4 v5 v7
du_hdrX_950 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
du_hdrX_950 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v7 v8 v9 v10 v11
           -> coe
                du_hdr_908 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v8)
                (coe
                   du_psOf_904
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_692
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v2))
                      (coe v0)))
                (coe v5)
         _ -> coe v6)
-- Once.LinCore.VCode.Compile.ChainFree.argOK
d_argOK_988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Maybe Integer -> Bool
d_argOK_988 ~v0 v1 v2 = du_argOK_988 v1 v2
du_argOK_988 :: Integer -> Maybe Integer -> Bool
du_argOK_988 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe eqInt (coe v2) (coe v0)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.back
d_back_996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_back_996 ~v0 v1 v2 v3 v4 v5 v6 v7 v8
  = du_back_996 v1 v2 v3 v4 v5 v6 v7 v8
du_back_996 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
du_back_996 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                du_argOK_988 (coe v4)
                (coe
                   du_argAt_496
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206 (coe v8))
                   (coe v6) (coe v2)))
             (coe
                du_hdrX_950 (coe v0) (coe v5) (coe v1) (coe v2) (coe v3)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v8)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand3
d_cand3_1028 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_cand3_1028 ~v0 v1 v2 v3 v4 v5 v6
  = du_cand3_1028 v1 v2 v3 v4 v5 v6
du_cand3_1028 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
du_cand3_1028 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    du_back_996 (coe v1) (coe v0) (coe v2) (coe v3) (coe v4) (coe v7)
                    (coe v8)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_692
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v0))
                       (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand2
d_cand2_1054 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  Integer ->
  Integer ->
  Maybe Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_cand2_1054 ~v0 v1 v2 v3 v4 v5 v6
  = du_cand2_1054 v1 v2 v3 v4 v5 v6
du_cand2_1054 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  Integer ->
  Integer ->
  Maybe Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
du_cand2_1054 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_cand3_1028 (coe v0) (coe v1) (coe v3) (coe v4) (coe v6)
             (coe du_jmpOf_448 (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand1
d_cand1_1078 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_cand1_1078 ~v0 v1 v2 v3 v4 = du_cand1_1078 v1 v2 v3 v4
du_cand1_1078 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
du_cand1_1078 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v3 of
         (:) v5 v6
           -> case coe v5 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                  -> case coe v6 of
                       []
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                              (coe du_badK_352 (coe v2))
                              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                              (coe
                                 du_cand2_1054 (coe v0) (coe v1) (coe v2) (coe v7) (coe v8)
                                 (coe du_loadOf_406 (coe v7) (coe v2)))
                       _ -> coe v4
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.ChainFree.orM
d_orM_1100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_orM_1100 ~v0 ~v1 v2 v3 = du_orM_1100 v2 v3
du_orM_1100 :: Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_orM_1100 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v0
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.firstC
d_firstC_1108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_firstC_1108 ~v0 v1 v2 v3 = du_firstC_1108 v1 v2 v3
du_firstC_1108 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
du_firstC_1108 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> coe
             du_orM_1100
             (coe
                du_cand1_1078 (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v3))
                (coe
                   du_freesK_324
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v3))))
             (coe
                du_firstC_1108 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.pickF
d_pickF_1122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_pickF_1122 ~v0 v1 v2 = du_pickF_1122 v1 v2
du_pickF_1122 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
du_pickF_1122 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v2
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.chainF
d_chainF_1130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_chainF_1130 ~v0 v1 = du_chainF_1130 v1
du_chainF_1130 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
du_chainF_1130 v0
  = coe
      du_pickF_1122 (coe v0)
      (coe
         du_firstC_1108 (coe v0) (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v0)))

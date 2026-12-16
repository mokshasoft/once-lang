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
d_body_242 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_242 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VBlock.params
d_params_244 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_244 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.blocks
d_blocks_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.entry
d_entry_262 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_262 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.frame
d_frame_264 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_264 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.name
d_name_266 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_266 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.params
d_params_268 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_268 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.retw
d_retw_270 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_270 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree.freesK
d_freesK_336 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_freesK_336 ~v0 v1 = du_freesK_336 v1
du_freesK_336 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_freesK_336 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> let v3 = coe du_freesK_336 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v4 v5
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v5))
                       (coe du_freesK_336 (coe v2))
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.badK
d_badK_364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_badK_364 ~v0 v1 = du_badK_364 v1
du_badK_364 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_badK_364 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> let v3 = coe du_badK_364 (coe v2) in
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
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v4 v5 v6
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.loadOf
d_loadOf_426 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
d_loadOf_426 ~v0 v1 v2 = du_loadOf_426 v1 v2
du_loadOf_426 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
du_loadOf_426 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> let v4 = coe du_loadOf_426 (coe v0) (coe v3) in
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
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3718)))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                       (coe du_loadOf_426 (coe v0) (coe v3))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.jmpOf
d_jmpOf_468 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_jmpOf_468 ~v0 v1 = du_jmpOf_468 v1
du_jmpOf_468 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_jmpOf_468 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe du_jmpOf_468 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.Br
d_Br_490 a0 = ()
data T_Br_490
  = C_br_492 Integer Integer [Integer] Integer [Integer]
-- Once.LinCore.VCode.Compile.ChainFree.brtOf
d_brtOf_494 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe T_Br_490
d_brtOf_494 ~v0 v1 = du_brtOf_494 v1
du_brtOf_494 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe T_Br_490
du_brtOf_494 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe du_brtOf_494 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_br_492 (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.argAt
d_argAt_516 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer -> Maybe Integer
d_argAt_516 ~v0 v1 v2 v3 = du_argAt_516 v1 v2 v3
du_argAt_516 :: [Integer] -> [Integer] -> Integer -> Maybe Integer
du_argAt_516 v0 v1 v2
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
                    (coe du_argAt_516 (coe v4) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.refsC
d_refsC_538 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_refsC_538 ~v0 v1 = du_refsC_538 v1
du_refsC_538 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_refsC_538 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe du_refsC_538 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.countL
d_countL_560 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Integer
d_countL_560 ~v0 v1 v2 = du_countL_560 v1 v2
du_countL_560 :: Integer -> [Integer] -> Integer
du_countL_560 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v2))
             (coe
                addInt (coe (1 :: Integer)) (coe du_countL_560 (coe v0) (coe v3)))
             (coe du_countL_560 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.refsTo
d_refsTo_570 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> Integer
d_refsTo_570 ~v0 v1 v2 v3 = du_refsTo_570 v1 v2 v3
du_refsTo_570 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> Integer
du_refsTo_570 v0 v1 v2
  = coe
      du_countL_560 (coe v0)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe du_refsC_538 (coe v1))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v3 ->
                  coe
                    du_refsC_538
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3))))
            (coe v2)))
-- Once.LinCore.VCode.Compile.ChainFree.preI
d_preI_580 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_preI_580 ~v0 v1 v2 = du_preI_580 v1 v2
du_preI_580 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_preI_580 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe du_preI_580 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.redir
d_redir_590 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_redir_590 ~v0 v1 v2 = du_redir_590 v1 v2
du_redir_590 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_redir_590 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe du_redir_590 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v2) (coe v0)
             (coe v4) (coe v5) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.updAt
d_updAt_622 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_updAt_622 ~v0 v1 v2 v3 = du_updAt_622 v1 v2 v3
du_updAt_622 ::
  Integer ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_updAt_622 v0 v1 v2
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
                       (coe du_updAt_622 (coe v5) (coe v1) (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.onBody
d_onBody_642 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_onBody_642 ~v0 v1 v2 = du_onBody_642 v1 v2
du_onBody_642 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_onBody_642 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v1))
      (coe
         v0 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1)))
-- Once.LinCore.VCode.Compile.ChainFree.keepL
d_keepL_648 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_keepL_648 ~v0 v1 v2 v3 = du_keepL_648 v1 v2 v3
du_keepL_648 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_keepL_648 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> let v5
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v3)
                     (coe du_keepL_648 (coe v0) (coe v1) (coe v4)) in
           coe
             (case coe v3 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe eqInt (coe v6) (coe v1))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v0) (coe v1))
                          (coe du_keepL_648 (coe v0) (coe v1) (coe v4)))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v3)
                          (coe du_keepL_648 (coe v0) (coe v1) (coe v4)))
                _ -> coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v3 v4 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
        -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.sinkI
d_sinkI_700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_sinkI_700 ~v0 v1 v2 v3 = du_sinkI_700 v1 v2 v3
du_sinkI_700 ::
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_sinkI_700 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_specT_1446
         (coe v2))
      (coe
         MAlonzo.Code.Data.Bool.Base.d_not_22
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8744'__30
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v0
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_350
                  (coe v2)))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8744'__30
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v0
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_352
                     (coe v2)))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v1
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_352
                     (coe v2))))))
-- Once.LinCore.VCode.Compile.ChainFree.sinkL
d_sinkL_708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_sinkL_708 ~v0 v1 v2 v3 v4 = du_sinkL_708 v1 v2 v3 v4
du_sinkL_708 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_sinkL_708 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v1)
                 (coe v2))
              (coe v3) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v5 v6
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_sinkI_700 (coe v0) (coe v1) (coe v5))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v5)
                   (coe du_sinkL_708 (coe v0) (coe v1) (coe v2) (coe v6)))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v1)
                      (coe v2))
                   (coe v3))
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.ChainFree.sinkLs
d_sinkLs_728 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_sinkLs_728 ~v0 v1 = du_sinkLs_728 v1
du_sinkLs_728 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_sinkLs_728 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> let v3
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
                     (coe du_sinkLs_728 (coe v2)) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v4 v5 v6
                  -> coe
                       du_sinkL_708 (coe v4) (coe v5) (coe v6)
                       (coe du_sinkLs_728 (coe v2))
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2 -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1 -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.atEnd
d_atEnd_758 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_atEnd_758 ~v0 v1 v2 = du_atEnd_758 v1 v2
du_atEnd_758 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_atEnd_758 v0 v1
  = let v2 = coe du_preI_580 (coe v0) (coe v1) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
           -> coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v3)
                (coe du_atEnd_758 (coe v0) (coe v4))
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.ChainFree.Way
d_Way_770 a0 = ()
data T_Way_770 = C_entryW_772 | C_blockW_774 Integer
-- Once.LinCore.VCode.Compile.ChainFree.atWay
d_atWay_776 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Way_770 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_atWay_776 ~v0 v1 = du_atWay_776 v1
du_atWay_776 ::
  T_Way_770 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_atWay_776 v0
  = case coe v0 of
      C_entryW_772
        -> coe
             (\ v1 v2 ->
                coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v2))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v2))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v2))
                  (coe
                     v1 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v2)))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v2))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v2)))
      C_blockW_774 v1
        -> coe
             (\ v2 v3 ->
                coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v3))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v3))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v3))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v3))
                  (coe
                     du_updAt_622 (coe v1) (coe du_onBody_642 (coe v2))
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v3)))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.rewrite′
d_rewrite'8242'_788 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_Way_770 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_rewrite'8242'_788 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_rewrite'8242'_788 v1 v2 v3 v4 v5 v6 v7
du_rewrite'8242'_788 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_Way_770 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_rewrite'8242'_788 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_atWay_776 v1
      (coe
         du_atEnd_758
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
               (coe
                  addInt (coe (1 :: Integer))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_2096
                     (coe v0)))
               (coe v4))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               du_updAt_622 (coe v3)
               (coe
                  du_onBody_642
                  (coe
                     du_redir_590
                     (coe
                        MAlonzo.Code.Data.List.Base.du_length_268
                        (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)))))
               (coe
                  du_updAt_622 (coe v2)
                  (coe
                     du_onBody_642
                     (coe
                        (\ v7 ->
                           coe
                             du_sinkLs_728
                             (coe
                                du_keepL_648
                                (coe
                                   addInt (coe (2 :: Integer))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_2096
                                      (coe v0)))
                                (coe v4) (coe v7)))))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130
                        (coe
                           addInt (coe (1 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_2096
                              (coe v0)))
                        (coe
                           addInt (coe (2 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_2096
                              (coe v0)))
                        (coe v5))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v6)
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)))
-- Once.LinCore.VCode.Compile.ChainFree.passes
d_passes_816 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Maybe Integer -> Bool
d_passes_816 ~v0 v1 v2 = du_passes_816 v1 v2
du_passes_816 :: Integer -> Maybe Integer -> Bool
du_passes_816 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe eqInt (coe v2) (coe v0)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.wayOK
d_wayOK_824 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer -> Integer -> [Integer] -> Maybe T_Br_490 -> Bool
d_wayOK_824 ~v0 v1 v2 v3 v4 v5 = du_wayOK_824 v1 v2 v3 v4 v5
du_wayOK_824 ::
  Integer ->
  Integer -> Integer -> [Integer] -> Maybe T_Br_490 -> Bool
du_wayOK_824 v0 v1 v2 v3 v4
  = let v5 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v4 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
           -> case coe v6 of
                C_br_492 v7 v8 v9 v10 v11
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
                                       du_passes_816 (coe v0)
                                       (coe du_argAt_516 (coe v3) (coe v11) (coe v0)))))
                       _ -> coe v5
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.ChainFree.wayIn
d_wayIn_852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Maybe T_Way_770
d_wayIn_852 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_wayIn_852 v1 v2 v3 v4 v5 v6 v7
du_wayIn_852 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Maybe T_Way_770
du_wayIn_852 v0 v1 v2 v3 v4 v5 v6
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
                   du_wayOK_824 (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe
                      du_brtOf_494
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v7)))))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe C_blockW_774 (coe v5)))
             (coe
                du_wayIn_852 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe addInt (coe (1 :: Integer)) (coe v5)) (coe v8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.way
d_way_882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  Integer -> Integer -> Integer -> [Integer] -> Maybe T_Way_770
d_way_882 ~v0 v1 v2 v3 v4 v5 v6 = du_way_882 v1 v2 v3 v4 v5 v6
du_way_882 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  Integer -> Integer -> Integer -> [Integer] -> Maybe T_Way_770
du_way_882 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_wayOK_824 (coe v2) (coe v3) (coe v4) (coe v5)
         (coe
            du_brtOf_494
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0))))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_entryW_772))
      (coe
         du_wayIn_852 (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)))
-- Once.LinCore.VCode.Compile.ChainFree.rewriteW
d_rewriteW_896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe T_Way_770 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_rewriteW_896 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_rewriteW_896 v1 v2 v3 v4 v5 v6 v7
du_rewriteW_896 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe T_Way_770 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_rewriteW_896 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                du_rewrite'8242'_788 (coe v0) (coe v7) (coe v1) (coe v2) (coe v3)
                (coe v4) (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.psOf
d_psOf_924 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [Integer]
d_psOf_924 ~v0 v1 = du_psOf_924 v1
du_psOf_924 ::
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [Integer]
du_psOf_924 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.hdr
d_hdr_928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_hdr_928 ~v0 v1 v2 v3 v4 v5 v6 v7 v8
  = du_hdr_928 v1 v2 v3 v4 v5 v6 v7 v8
du_hdr_928 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_hdr_928 v0 v1 v2 v3 v4 v5 v6 v7
  = let v8 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v7 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v9 v10 v11 v12 v13
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      du_wayOK_824 (coe v3) (coe v5) (coe v0) (coe v6)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe C_br_492 (coe v9) (coe v10) (coe v11) (coe v12) (coe v13))))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe
                         eqInt
                         (coe
                            du_refsTo_570 (coe v1)
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v2))
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v2)))
                         (coe (1 :: Integer)))
                      (coe
                         eqInt
                         (coe
                            du_refsTo_570 (coe v0)
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v2))
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v2)))
                         (coe (2 :: Integer)))))
                (coe
                   du_rewriteW_896 (coe v2) (coe v0) (coe v1) (coe v3) (coe v4)
                   (coe v5)
                   (coe
                      du_way_882 (coe v2) (coe v1) (coe v3) (coe v5) (coe v0) (coe v6)))
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         _ -> coe v8)
-- Once.LinCore.VCode.Compile.ChainFree.hdrX
d_hdrX_970 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_hdrX_970 ~v0 v1 v2 v3 v4 v5 ~v6 v7
  = du_hdrX_970 v1 v2 v3 v4 v5 v7
du_hdrX_970 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_hdrX_970 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v7 v8 v9 v10 v11
           -> coe
                du_hdr_928 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v8)
                (coe
                   du_psOf_924
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_732
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v2))
                      (coe v0)))
                (coe v5)
         _ -> coe v6)
-- Once.LinCore.VCode.Compile.ChainFree.argOK
d_argOK_1008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Maybe Integer -> Bool
d_argOK_1008 ~v0 v1 v2 = du_argOK_1008 v1 v2
du_argOK_1008 :: Integer -> Maybe Integer -> Bool
du_argOK_1008 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe eqInt (coe v2) (coe v0)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.back
d_back_1016 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_back_1016 ~v0 v1 v2 v3 v4 v5 v6 v7 v8
  = du_back_1016 v1 v2 v3 v4 v5 v6 v7 v8
du_back_1016 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_back_1016 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                du_argOK_1008 (coe v4)
                (coe
                   du_argAt_516
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v8))
                   (coe v6) (coe v2)))
             (coe
                du_hdrX_970 (coe v0) (coe v5) (coe v1) (coe v2) (coe v3)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand3
d_cand3_1048 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_cand3_1048 ~v0 v1 v2 v3 v4 v5 v6
  = du_cand3_1048 v1 v2 v3 v4 v5 v6
du_cand3_1048 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_cand3_1048 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    du_back_1016 (coe v1) (coe v0) (coe v2) (coe v3) (coe v4) (coe v7)
                    (coe v8)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_732
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))
                       (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand2
d_cand2_1074 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer ->
  Integer ->
  Maybe Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_cand2_1074 ~v0 v1 v2 v3 v4 v5 v6
  = du_cand2_1074 v1 v2 v3 v4 v5 v6
du_cand2_1074 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer ->
  Integer ->
  Maybe Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_cand2_1074 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_cand3_1048 (coe v0) (coe v1) (coe v3) (coe v4) (coe v6)
             (coe du_jmpOf_468 (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand1
d_cand1_1098 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_cand1_1098 ~v0 v1 v2 v3 v4 = du_cand1_1098 v1 v2 v3 v4
du_cand1_1098 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_cand1_1098 v0 v1 v2 v3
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
                              (coe du_badK_364 (coe v2))
                              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                              (coe
                                 du_cand2_1074 (coe v0) (coe v1) (coe v2) (coe v7) (coe v8)
                                 (coe du_loadOf_426 (coe v7) (coe v2)))
                       _ -> coe v4
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.ChainFree.orM
d_orM_1120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_orM_1120 ~v0 ~v1 v2 v3 = du_orM_1120 v2 v3
du_orM_1120 :: Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_orM_1120 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v0
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.firstC
d_firstC_1128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_firstC_1128 ~v0 v1 v2 v3 = du_firstC_1128 v1 v2 v3
du_firstC_1128 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_firstC_1128 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> coe
             du_orM_1120
             (coe
                du_cand1_1098 (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3))
                (coe
                   du_freesK_336
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3))))
             (coe
                du_firstC_1128 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.pickF
d_pickF_1142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_pickF_1142 ~v0 v1 v2 = du_pickF_1142 v1 v2
du_pickF_1142 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_pickF_1142 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v2
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.chainF
d_chainF_1150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_chainF_1150 ~v0 v1 = du_chainF_1150 v1
du_chainF_1150 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_chainF_1150 v0
  = coe
      du_pickF_1142 (coe v0)
      (coe
         du_firstC_1128 (coe v0) (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)))

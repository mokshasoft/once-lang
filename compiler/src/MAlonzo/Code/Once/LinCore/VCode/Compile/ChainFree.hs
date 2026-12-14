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
d_body_212 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_body_212 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VBlock.params
d_params_214 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 -> [AgdaAny]
d_params_214 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_166 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.blocks
d_blocks_230 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158]
d_blocks_230 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.entry
d_entry_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_entry_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.frame
d_frame_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> Integer
d_frame_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_192 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.name
d_name_236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_190 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.params
d_params_238 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> [AgdaAny]
d_params_238 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_194 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.retw
d_retw_240 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> Integer
d_retw_240 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_200 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree.freesK
d_freesK_278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_freesK_278 ~v0 v1 = du_freesK_278 v1
du_freesK_278 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_freesK_278 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 v1 v2
        -> let v3 = coe du_freesK_278 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v4 v5
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v5))
                       (coe du_freesK_278 (coe v2))
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_154
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.badK
d_badK_306 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 -> Bool
d_badK_306 ~v0 v1 = du_badK_306 v1
du_badK_306 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 -> Bool
du_badK_306 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 v1 v2
        -> let v3 = coe du_badK_306 (coe v2) in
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
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_154
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.loadOf
d_loadOf_360 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 -> Maybe Integer
d_loadOf_360 ~v0 v1 v2 = du_loadOf_360 v1 v2
du_loadOf_360 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 -> Maybe Integer
du_loadOf_360 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 v2 v3
        -> let v4 = coe du_loadOf_360 (coe v0) (coe v3) in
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
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3558)))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                       (coe du_loadOf_360 (coe v0) (coe v3))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v2 v3 v4 v5 v6
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_154
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.jmpOf
d_jmpOf_402 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_jmpOf_402 ~v0 v1 = du_jmpOf_402 v1
du_jmpOf_402 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_jmpOf_402 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 v1 v2
        -> coe du_jmpOf_402 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_154
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.Br
d_Br_424 a0 = ()
data T_Br_424
  = C_br_426 Integer Integer [Integer] Integer [Integer]
-- Once.LinCore.VCode.Compile.ChainFree.brtOf
d_brtOf_428 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  Maybe T_Br_424
d_brtOf_428 ~v0 v1 = du_brtOf_428 v1
du_brtOf_428 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  Maybe T_Br_424
du_brtOf_428 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 v1 v2
        -> coe du_brtOf_428 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_br_426 (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_154
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.argAt
d_argAt_450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer -> Maybe Integer
d_argAt_450 ~v0 v1 v2 v3 = du_argAt_450 v1 v2 v3
du_argAt_450 :: [Integer] -> [Integer] -> Integer -> Maybe Integer
du_argAt_450 v0 v1 v2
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
                    (coe du_argAt_450 (coe v4) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.refsC
d_refsC_472 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 -> [Integer]
d_refsC_472 ~v0 v1 = du_refsC_472 v1
du_refsC_472 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 -> [Integer]
du_refsC_472 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 v1 v2
        -> coe du_refsC_472 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_154
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.countL
d_countL_494 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Integer
d_countL_494 ~v0 v1 v2 = du_countL_494 v1 v2
du_countL_494 :: Integer -> [Integer] -> Integer
du_countL_494 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v2))
             (coe
                addInt (coe (1 :: Integer)) (coe du_countL_494 (coe v0) (coe v3)))
             (coe du_countL_494 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.refsTo
d_refsTo_504 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] -> Integer
d_refsTo_504 ~v0 v1 v2 v3 = du_refsTo_504 v1 v2 v3
du_refsTo_504 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] -> Integer
du_refsTo_504 v0 v1 v2
  = coe
      du_countL_494 (coe v0)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe du_refsC_472 (coe v1))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v3 ->
                  coe
                    du_refsC_472
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v3))))
            (coe v2)))
-- Once.LinCore.VCode.Compile.ChainFree.preI
d_preI_514 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_preI_514 ~v0 v1 v2 = du_preI_514 v1 v2
du_preI_514 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
du_preI_514 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 (coe v2)
             (coe du_preI_514 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.redir
d_redir_524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_redir_524 ~v0 v1 v2 v3 = du_redir_524 v1 v2 v3
du_redir_524 ::
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
du_redir_524 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 (coe v3)
             (coe du_redir_524 (coe v0) (coe v1) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 v3 v4 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v3 v4 v5 v6 v7
        -> coe
             du_preI_514 (coe v1)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 (coe v3) (coe v0)
                (coe v5) (coe v6) (coe v7))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v3 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_154 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.unfree
d_unfree_566 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_unfree_566 ~v0 v1 v2 = du_unfree_566 v1 v2
du_unfree_566 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
du_unfree_566 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 v2 v3
        -> let v4
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 (coe v2)
                     (coe du_unfree_566 (coe v0) (coe v3)) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v5 v6
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe eqInt (coe v5) (coe v0)) (coe du_unfree_566 (coe v0) (coe v3))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 (coe v2)
                          (coe du_unfree_566 (coe v0) (coe v3)))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v2 v3 v4 v5 v6
        -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_154 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.updAt
d_updAt_606 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158]
d_updAt_606 ~v0 v1 v2 v3 = du_updAt_606 v1 v2 v3
du_updAt_606 ::
  Integer ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158]
du_updAt_606 v0 v1 v2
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
                       (coe du_updAt_606 (coe v5) (coe v1) (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.onBody
d_onBody_626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158
d_onBody_626 ~v0 v1 v2 = du_onBody_626 v1 v2
du_onBody_626 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158
du_onBody_626 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_170
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_166 (coe v1))
      (coe
         v0 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v1)))
-- Once.LinCore.VCode.Compile.ChainFree.rewrite′
d_rewrite'8242'_632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_rewrite'8242'_632 ~v0 v1 v2 v3 v4 v5 v6
  = du_rewrite'8242'_632 v1 v2 v3 v4 v5 v6
du_rewrite'8242'_632 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
du_rewrite'8242'_632 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_202
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_190 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_192 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_194 (coe v0))
      (coe
         du_redir_524
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
               (coe
                  addInt (coe (1 :: Integer))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1898
                     (coe v0)))
               (coe v3))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196 (coe v0)))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_updAt_606 (coe v2)
            (coe
               du_onBody_626
               (coe
                  du_redir_524
                  (coe
                     MAlonzo.Code.Data.List.Base.du_length_268
                     (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0)))
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
            (coe
               du_updAt_606 (coe v1)
               (coe du_onBody_626 (coe du_unfree_566 (coe v3)))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0))))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_170
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150
                  (coe
                     addInt (coe (1 :: Integer))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1898
                        (coe v0)))
                  (coe v5) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                  (coe
                     addInt (coe (1 :: Integer))
                     (coe
                        MAlonzo.Code.Data.List.Base.du_length_268
                        (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        addInt (coe (1 :: Integer))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1898
                           (coe v0)))
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_170
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        addInt (coe (2 :: Integer))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1898
                           (coe v0)))
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                        (coe
                           addInt (coe (3 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1898
                              (coe v0)))
                        (coe
                           addInt (coe (2 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1898
                              (coe v0)))
                        (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3558))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150
                        (coe
                           addInt (coe (3 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1898
                              (coe v0)))
                        (coe
                           addInt (coe (2 :: Integer))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_length_268
                              (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0))))
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              addInt (coe (2 :: Integer))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1898
                                 (coe v0)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                        (coe
                           addInt (coe (1 :: Integer))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_length_268
                              (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0))))
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              addInt (coe (3 :: Integer))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1898
                                 (coe v0)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_170
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe
                           addInt (coe (4 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1898
                              (coe v0)))
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130
                           (coe
                              addInt (coe (1 :: Integer))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1898
                                 (coe v0)))
                           (coe
                              addInt (coe (4 :: Integer))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1898
                                 (coe v0)))
                           (coe v4))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 (coe v5)
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_200 (coe v0))
-- Once.LinCore.VCode.Compile.ChainFree.entryOK
d_entryOK_664 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Integer -> Maybe T_Br_424 -> Bool
d_entryOK_664 ~v0 v1 v2 v3 v4 = du_entryOK_664 v1 v2 v3 v4
du_entryOK_664 ::
  Integer -> Integer -> Integer -> Maybe T_Br_424 -> Bool
du_entryOK_664 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v3 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
           -> case coe v5 of
                C_br_426 v6 v7 v8 v9 v10
                  -> case coe v8 of
                       []
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                              (coe eqInt (coe v6) (coe v0))
                              (coe
                                 MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                 (coe eqInt (coe v7) (coe v1)) (coe eqInt (coe v9) (coe v2)))
                       _ -> coe v4
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.ChainFree.hdr
d_hdr_688 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_hdr_688 ~v0 v1 v2 v3 v4 v5 ~v6 v7 v8
  = du_hdr_688 v1 v2 v3 v4 v5 v7 v8
du_hdr_688 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
du_hdr_688 v0 v1 v2 v3 v4 v5 v6
  = let v7 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v6 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v8 v9 v10 v11 v12
           -> case coe v10 of
                []
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe eqInt (coe v8) (coe v3))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                             (coe eqInt (coe v9) (coe v5))
                             (coe
                                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                (coe eqInt (coe v11) (coe v0))
                                (coe
                                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                   (coe
                                      du_entryOK_664 (coe v3) (coe v5) (coe v0)
                                      (coe
                                         du_brtOf_428
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196
                                            (coe v2))))
                                   (coe
                                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                      (coe
                                         eqInt
                                         (coe
                                            du_refsTo_504 (coe v1)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196
                                               (coe v2))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198
                                               (coe v2)))
                                         (coe (1 :: Integer)))
                                      (coe
                                         eqInt
                                         (coe
                                            du_refsTo_504 (coe v0)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196
                                               (coe v2))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198
                                               (coe v2)))
                                         (coe (2 :: Integer))))))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                          (coe
                             du_rewrite'8242'_632 (coe v2) (coe v0) (coe v1) (coe v3) (coe v4)
                             (coe v5)))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                _ -> coe v7
         _ -> coe v7)
-- Once.LinCore.VCode.Compile.ChainFree.hdrX
d_hdrX_728 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_hdrX_728 ~v0 v1 v2 v3 v4 v5 ~v6 v7
  = du_hdrX_728 v1 v2 v3 v4 v5 v7
du_hdrX_728 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
du_hdrX_728 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v7 v8 v9 v10 v11
           -> coe
                du_hdr_688 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v8)
                (coe v5)
         _ -> coe v6)
-- Once.LinCore.VCode.Compile.ChainFree.argOK
d_argOK_766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Maybe Integer -> Bool
d_argOK_766 ~v0 v1 v2 = du_argOK_766 v1 v2
du_argOK_766 :: Integer -> Maybe Integer -> Bool
du_argOK_766 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe eqInt (coe v2) (coe v0)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.back
d_back_774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_back_774 ~v0 v1 v2 v3 v4 v5 v6 v7 v8
  = du_back_774 v1 v2 v3 v4 v5 v6 v7 v8
du_back_774 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
du_back_774 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                du_argOK_766 (coe v4)
                (coe
                   du_argAt_450
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_166 (coe v8))
                   (coe v6) (coe v2)))
             (coe
                du_hdrX_728 (coe v0) (coe v5) (coe v1) (coe v2) (coe v3)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v8)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand3
d_cand3_806 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_cand3_806 ~v0 v1 v2 v3 v4 v5 v6 = du_cand3_806 v1 v2 v3 v4 v5 v6
du_cand3_806 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
du_cand3_806 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    du_back_774 (coe v1) (coe v0) (coe v2) (coe v3) (coe v4) (coe v7)
                    (coe v8)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_580
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0))
                       (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand2
d_cand2_832 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  Integer ->
  Integer ->
  Maybe Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_cand2_832 ~v0 v1 v2 v3 v4 v5 v6 = du_cand2_832 v1 v2 v3 v4 v5 v6
du_cand2_832 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  Integer ->
  Integer ->
  Maybe Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
du_cand2_832 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_cand3_806 (coe v0) (coe v1) (coe v3) (coe v4) (coe v6)
             (coe du_jmpOf_402 (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand1
d_cand1_856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_cand1_856 ~v0 v1 v2 v3 v4 = du_cand1_856 v1 v2 v3 v4
du_cand1_856 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
du_cand1_856 v0 v1 v2 v3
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
                              (coe du_badK_306 (coe v2))
                              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                              (coe
                                 du_cand2_832 (coe v0) (coe v1) (coe v2) (coe v7) (coe v8)
                                 (coe du_loadOf_360 (coe v7) (coe v2)))
                       _ -> coe v4
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.ChainFree.orM
d_orM_878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_orM_878 ~v0 ~v1 v2 v3 = du_orM_878 v2 v3
du_orM_878 :: Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_orM_878 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v0
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.firstC
d_firstC_886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_firstC_886 ~v0 v1 v2 v3 = du_firstC_886 v1 v2 v3
du_firstC_886 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
du_firstC_886 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> coe
             du_orM_878
             (coe
                du_cand1_856 (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v3))
                (coe
                   du_freesK_278
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v3))))
             (coe
                du_firstC_886 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.pickF
d_pickF_900 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_pickF_900 ~v0 v1 v2 = du_pickF_900 v1 v2
du_pickF_900 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
du_pickF_900 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v2
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.chainF
d_chainF_908 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_chainF_908 ~v0 v1 = du_chainF_908 v1
du_chainF_908 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
du_chainF_908 v0
  = coe
      du_pickF_900 (coe v0)
      (coe
         du_firstC_886 (coe v0) (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0)))

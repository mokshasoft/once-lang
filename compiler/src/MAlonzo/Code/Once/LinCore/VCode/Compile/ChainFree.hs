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
d_body_226 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
d_body_226 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VBlock.params
d_params_228 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 -> [AgdaAny]
d_params_228 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_180 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.blocks
d_blocks_244 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172]
d_blocks_244 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.entry
d_entry_246 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
d_entry_246 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.frame
d_frame_248 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> Integer
d_frame_248 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_206 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.name
d_name_250 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_250 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_204 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.params
d_params_252 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> [AgdaAny]
d_params_252 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_208 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.retw
d_retw_254 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> Integer
d_retw_254 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_214 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree.freesK
d_freesK_298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_freesK_298 ~v0 v1 = du_freesK_298 v1
du_freesK_298 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_freesK_298 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v1 v2
        -> let v3 = coe du_freesK_298 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v4 v5
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v5))
                       (coe du_freesK_298 (coe v2))
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.badK
d_badK_326 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> Bool
d_badK_326 ~v0 v1 = du_badK_326 v1
du_badK_326 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> Bool
du_badK_326 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v1 v2
        -> let v3 = coe du_badK_326 (coe v2) in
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
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.loadOf
d_loadOf_380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> Maybe Integer
d_loadOf_380 ~v0 v1 v2 = du_loadOf_380 v1 v2
du_loadOf_380 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> Maybe Integer
du_loadOf_380 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v2 v3
        -> let v4 = coe du_loadOf_380 (coe v0) (coe v3) in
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
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3692)))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                       (coe du_loadOf_380 (coe v0) (coe v3))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v2 v3 v4 v5 v6
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.jmpOf
d_jmpOf_422 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_jmpOf_422 ~v0 v1 = du_jmpOf_422 v1
du_jmpOf_422 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_jmpOf_422 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v1 v2
        -> coe du_jmpOf_422 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.Br
d_Br_444 a0 = ()
data T_Br_444
  = C_br_446 Integer Integer [Integer] Integer [Integer]
-- Once.LinCore.VCode.Compile.ChainFree.brtOf
d_brtOf_448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  Maybe T_Br_444
d_brtOf_448 ~v0 v1 = du_brtOf_448 v1
du_brtOf_448 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  Maybe T_Br_444
du_brtOf_448 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v1 v2
        -> coe du_brtOf_448 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_br_446 (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.argAt
d_argAt_470 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer -> Maybe Integer
d_argAt_470 ~v0 v1 v2 v3 = du_argAt_470 v1 v2 v3
du_argAt_470 :: [Integer] -> [Integer] -> Integer -> Maybe Integer
du_argAt_470 v0 v1 v2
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
                    (coe du_argAt_470 (coe v4) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.refsC
d_refsC_492 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> [Integer]
d_refsC_492 ~v0 v1 = du_refsC_492 v1
du_refsC_492 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> [Integer]
du_refsC_492 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v1 v2
        -> coe du_refsC_492 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.countL
d_countL_514 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Integer
d_countL_514 ~v0 v1 v2 = du_countL_514 v1 v2
du_countL_514 :: Integer -> [Integer] -> Integer
du_countL_514 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v2))
             (coe
                addInt (coe (1 :: Integer)) (coe du_countL_514 (coe v0) (coe v3)))
             (coe du_countL_514 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.refsTo
d_refsTo_524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] -> Integer
d_refsTo_524 ~v0 v1 v2 v3 = du_refsTo_524 v1 v2 v3
du_refsTo_524 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] -> Integer
du_refsTo_524 v0 v1 v2
  = coe
      du_countL_514 (coe v0)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe du_refsC_492 (coe v1))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v3 ->
                  coe
                    du_refsC_492
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v3))))
            (coe v2)))
-- Once.LinCore.VCode.Compile.ChainFree.preI
d_preI_534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
d_preI_534 ~v0 v1 v2 = du_preI_534 v1 v2
du_preI_534 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
du_preI_534 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 (coe v2)
             (coe du_preI_534 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.redir
d_redir_544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
d_redir_544 ~v0 v1 v2 v3 = du_redir_544 v1 v2 v3
du_redir_544 ::
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
du_redir_544 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 (coe v3)
             (coe du_redir_544 (coe v0) (coe v1) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v3 v4 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v3 v4 v5 v6 v7
        -> coe
             du_preI_534 (coe v1)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 (coe v3) (coe v0)
                (coe v5) (coe v6) (coe v7))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v3 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.unfree
d_unfree_586 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
d_unfree_586 ~v0 v1 v2 = du_unfree_586 v1 v2
du_unfree_586 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
du_unfree_586 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v2 v3
        -> let v4
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 (coe v2)
                     (coe du_unfree_586 (coe v0) (coe v3)) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v5 v6
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe eqInt (coe v5) (coe v0)) (coe du_unfree_586 (coe v0) (coe v3))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 (coe v2)
                          (coe du_unfree_586 (coe v0) (coe v3)))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v2 v3 v4 v5 v6
        -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.updAt
d_updAt_626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172]
d_updAt_626 ~v0 v1 v2 v3 = du_updAt_626 v1 v2 v3
du_updAt_626 ::
  Integer ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172]
du_updAt_626 v0 v1 v2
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
                       (coe du_updAt_626 (coe v5) (coe v1) (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.onBody
d_onBody_646 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172
d_onBody_646 ~v0 v1 v2 = du_onBody_646 v1 v2
du_onBody_646 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172
du_onBody_646 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_184
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_180 (coe v1))
      (coe
         v0 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v1)))
-- Once.LinCore.VCode.Compile.ChainFree.rewrite′
d_rewrite'8242'_652 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
d_rewrite'8242'_652 ~v0 v1 v2 v3 v4 v5 v6
  = du_rewrite'8242'_652 v1 v2 v3 v4 v5 v6
du_rewrite'8242'_652 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
du_rewrite'8242'_652 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_216
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_204 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_206 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_208 (coe v0))
      (coe
         du_redir_544
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
               (coe
                  addInt (coe (1 :: Integer))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1932
                     (coe v0)))
               (coe v3))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v0)))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_updAt_626 (coe v2)
            (coe
               du_onBody_646
               (coe
                  du_redir_544
                  (coe
                     MAlonzo.Code.Data.List.Base.du_length_268
                     (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0)))
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
            (coe
               du_updAt_626 (coe v1)
               (coe du_onBody_646 (coe du_unfree_586 (coe v3)))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0))))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_184
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164
                  (coe
                     addInt (coe (1 :: Integer))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1932
                        (coe v0)))
                  (coe v5) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                  (coe
                     addInt (coe (1 :: Integer))
                     (coe
                        MAlonzo.Code.Data.List.Base.du_length_268
                        (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        addInt (coe (1 :: Integer))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1932
                           (coe v0)))
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_184
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        addInt (coe (2 :: Integer))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1932
                           (coe v0)))
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                        (coe
                           addInt (coe (3 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1932
                              (coe v0)))
                        (coe
                           addInt (coe (2 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1932
                              (coe v0)))
                        (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3692))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164
                        (coe
                           addInt (coe (3 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1932
                              (coe v0)))
                        (coe
                           addInt (coe (2 :: Integer))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_length_268
                              (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0))))
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              addInt (coe (2 :: Integer))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1932
                                 (coe v0)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                        (coe
                           addInt (coe (1 :: Integer))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_length_268
                              (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0))))
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              addInt (coe (3 :: Integer))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1932
                                 (coe v0)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_184
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe
                           addInt (coe (4 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1932
                              (coe v0)))
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130
                           (coe
                              addInt (coe (1 :: Integer))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1932
                                 (coe v0)))
                           (coe
                              addInt (coe (4 :: Integer))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1932
                                 (coe v0)))
                           (coe v4))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 (coe v5)
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_214 (coe v0))
-- Once.LinCore.VCode.Compile.ChainFree.entryOK
d_entryOK_684 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Integer -> Maybe T_Br_444 -> Bool
d_entryOK_684 ~v0 v1 v2 v3 v4 = du_entryOK_684 v1 v2 v3 v4
du_entryOK_684 ::
  Integer -> Integer -> Integer -> Maybe T_Br_444 -> Bool
du_entryOK_684 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v3 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
           -> case coe v5 of
                C_br_446 v6 v7 v8 v9 v10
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
d_hdr_708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
d_hdr_708 ~v0 v1 v2 v3 v4 v5 ~v6 v7 v8
  = du_hdr_708 v1 v2 v3 v4 v5 v7 v8
du_hdr_708 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
du_hdr_708 v0 v1 v2 v3 v4 v5 v6
  = let v7 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v6 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v8 v9 v10 v11 v12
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
                                      du_entryOK_684 (coe v3) (coe v5) (coe v0)
                                      (coe
                                         du_brtOf_448
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210
                                            (coe v2))))
                                   (coe
                                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                      (coe
                                         eqInt
                                         (coe
                                            du_refsTo_524 (coe v1)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210
                                               (coe v2))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212
                                               (coe v2)))
                                         (coe (1 :: Integer)))
                                      (coe
                                         eqInt
                                         (coe
                                            du_refsTo_524 (coe v0)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210
                                               (coe v2))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212
                                               (coe v2)))
                                         (coe (2 :: Integer))))))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                          (coe
                             du_rewrite'8242'_652 (coe v2) (coe v0) (coe v1) (coe v3) (coe v4)
                             (coe v5)))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                _ -> coe v7
         _ -> coe v7)
-- Once.LinCore.VCode.Compile.ChainFree.hdrX
d_hdrX_748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
d_hdrX_748 ~v0 v1 v2 v3 v4 v5 ~v6 v7
  = du_hdrX_748 v1 v2 v3 v4 v5 v7
du_hdrX_748 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
du_hdrX_748 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v7 v8 v9 v10 v11
           -> coe
                du_hdr_708 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v8)
                (coe v5)
         _ -> coe v6)
-- Once.LinCore.VCode.Compile.ChainFree.argOK
d_argOK_786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Maybe Integer -> Bool
d_argOK_786 ~v0 v1 v2 = du_argOK_786 v1 v2
du_argOK_786 :: Integer -> Maybe Integer -> Bool
du_argOK_786 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe eqInt (coe v2) (coe v0)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.back
d_back_794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
d_back_794 ~v0 v1 v2 v3 v4 v5 v6 v7 v8
  = du_back_794 v1 v2 v3 v4 v5 v6 v7 v8
du_back_794 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
du_back_794 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                du_argOK_786 (coe v4)
                (coe
                   du_argAt_470
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_180 (coe v8))
                   (coe v6) (coe v2)))
             (coe
                du_hdrX_748 (coe v0) (coe v5) (coe v1) (coe v2) (coe v3)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v8)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand3
d_cand3_826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
d_cand3_826 ~v0 v1 v2 v3 v4 v5 v6 = du_cand3_826 v1 v2 v3 v4 v5 v6
du_cand3_826 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
du_cand3_826 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    du_back_794 (coe v1) (coe v0) (coe v2) (coe v3) (coe v4) (coe v7)
                    (coe v8)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_616
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0))
                       (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand2
d_cand2_852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  Integer ->
  Integer ->
  Maybe Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
d_cand2_852 ~v0 v1 v2 v3 v4 v5 v6 = du_cand2_852 v1 v2 v3 v4 v5 v6
du_cand2_852 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  Integer ->
  Integer ->
  Maybe Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
du_cand2_852 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_cand3_826 (coe v0) (coe v1) (coe v3) (coe v4) (coe v6)
             (coe du_jmpOf_422 (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand1
d_cand1_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
d_cand1_876 ~v0 v1 v2 v3 v4 = du_cand1_876 v1 v2 v3 v4
du_cand1_876 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
du_cand1_876 v0 v1 v2 v3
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
                              (coe du_badK_326 (coe v2))
                              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                              (coe
                                 du_cand2_852 (coe v0) (coe v1) (coe v2) (coe v7) (coe v8)
                                 (coe du_loadOf_380 (coe v7) (coe v2)))
                       _ -> coe v4
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.ChainFree.orM
d_orM_898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_orM_898 ~v0 ~v1 v2 v3 = du_orM_898 v2 v3
du_orM_898 :: Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_orM_898 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v0
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.firstC
d_firstC_906 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
d_firstC_906 ~v0 v1 v2 v3 = du_firstC_906 v1 v2 v3
du_firstC_906 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
du_firstC_906 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> coe
             du_orM_898
             (coe
                du_cand1_876 (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v3))
                (coe
                   du_freesK_298
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v3))))
             (coe
                du_firstC_906 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.pickF
d_pickF_920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
d_pickF_920 ~v0 v1 v2 = du_pickF_920 v1 v2
du_pickF_920 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
du_pickF_920 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v2
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.chainF
d_chainF_928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
d_chainF_928 ~v0 v1 = du_chainF_928 v1
du_chainF_928 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
du_chainF_928 v0
  = coe
      du_pickF_920 (coe v0)
      (coe
         du_firstC_906 (coe v0) (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0)))

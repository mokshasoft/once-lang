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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify where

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
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Sink
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.Simplify._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Simplify._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Simplify._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Simplify._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Simplify._.VBlock.body
d_body_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VBlock.params
d_params_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.blocks
d_blocks_274 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_274 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.entry
d_entry_276 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_276 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.frame
d_frame_278 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_278 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.name
d_name_280 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_280 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.params
d_params_282 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_282 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.retw
d_retw_284 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_284 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify.usesK
d_usesK_364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_usesK_364 ~v0 v1 = du_usesK_364 v1
du_usesK_364 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_usesK_364 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_364 (coe v1))
             (coe du_usesK_364 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.countN
d_countN_386 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Integer
d_countN_386 ~v0 v1 v2 = du_countN_386 v1 v2
du_countN_386 :: Integer -> [Integer] -> Integer
du_countN_386 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             addInt (coe du_countN_386 (coe v0) (coe v3))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v0) (coe v2)) (coe (1 :: Integer))
                (coe (0 :: Integer)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.renI
d_renI_396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_renI_396 ~v0 v1 v2 = du_renI_396 v1 v2
du_renI_396 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_renI_396 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v0 v2)
             (coe v0 v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0 v2)
             (coe v0 v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v0 v2)
             (coe v3) (coe v0 v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 (coe v0 v2)
             (coe v0 v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 (coe v2)
             (coe v0 v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 (coe v2)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v3))
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 (coe v0 v2)
             (coe v0 v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 (coe v0 v2)
             (coe v0 v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v2)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v3))
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 (coe v0 v2)
             (coe v3)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 (coe v0 v2)
             (coe v0 v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v2
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 (coe v0 v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v2
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 (coe v0 v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfits_170 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vroom_174 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vkeep_178 v2
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vkeep_178 (coe v0 v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 (coe v2)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v3))
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.renK
d_renK_560 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_renK_560 ~v0 v1 v2 = du_renK_560 v1 v2
du_renK_560 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_renK_560 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
             (coe du_renI_396 (coe v0) (coe v2))
             (coe du_renK_560 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v2)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v0 v2)
             (coe v3)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
             (coe v5)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.zipσ
d_zipσ_592 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer -> Integer
d_zipσ_592 ~v0 v1 v2 v3 = du_zipσ_592 v1 v2 v3
du_zipσ_592 :: [Integer] -> [Integer] -> Integer -> Integer
du_zipσ_592 v0 v1 v2
  = case coe v0 of
      [] -> coe v2
      (:) v3 v4
        -> case coe v1 of
             [] -> coe v2
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v3) (coe v2)) (coe v5)
                    (coe du_zipσ_592 (coe v4) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.pickL
d_pickL_616 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
d_pickL_616 ~v0 ~v1 v2 v3 v4 = du_pickL_616 v2 v3 v4
du_pickL_616 :: Integer -> AgdaAny -> AgdaAny -> AgdaAny
du_pickL_616 v0 v1 v2
  = case coe v0 of
      0 -> coe v1
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Simplify.litK
d_litK_626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_litK_626 ~v0 v1 v2 = du_litK_626 v1 v2
du_litK_626 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_litK_626 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             du_litI_628 (coe v0) (coe v2) (coe du_litK_626 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.litI
d_litI_628 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_litI_628 ~v0 v1 v2 v3 = du_litI_628 v1 v2 v3
du_litI_628 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_litI_628 v0 v1 v2
  = let v3
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
              (coe v2) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v4 v5
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v6 v7 v8 v9 v10
                  -> coe
                       du_litIf_630
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe eqInt (coe v4) (coe v6))
                          (coe
                             eqInt (coe du_countN_386 (coe v4) (coe v0)) (coe (1 :: Integer))))
                       (coe v1) (coe v2)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                          (coe du_pickL_616 (coe v5) (coe v7) (coe v9))
                          (coe du_pickL_616 (coe v5) (coe v8) (coe v10)))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.VCode.Compile.Simplify.litIf
d_litIf_630 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_litIf_630 ~v0 v1 v2 v3 v4 = du_litIf_630 v1 v2 v3 v4
du_litIf_630 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_litIf_630 v0 v1 v2 v3
  = if coe v0
      then coe v3
      else coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
             (coe v2)
-- Once.LinCore.VCode.Compile.Simplify.refsK
d_refsK_696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_refsK_696 ~v0 v1 = du_refsK_696 v1
du_refsK_696 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_refsK_696 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe du_refsK_696 (coe v2)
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
-- Once.LinCore.VCode.Compile.Simplify.bodyAt
d_bodyAt_718 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_bodyAt_718 ~v0 v1 v2 = du_bodyAt_718 v1 v2
du_bodyAt_718 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_bodyAt_718 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_bodyAt_718 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.refsAt
d_refsAt_732 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
d_refsAt_732 ~v0 v1 v2 = du_refsAt_732 v1 v2
du_refsAt_732 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
du_refsAt_732 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         coe
           du_refsK_696
           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe du_bodyAt_718 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.addNew
d_addNew_740 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_addNew_740 ~v0 v1 v2 = du_addNew_740 v1 v2
du_addNew_740 :: [Integer] -> [Integer] -> [Integer]
du_addNew_740 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v2 v1)
             (coe du_addNew_740 (coe v3) (coe v1))
             (coe
                du_addNew_740 (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v1)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.reachN
d_reachN_750 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer]
d_reachN_750 v0 v1 v2 v3
  = case coe v1 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                d_more_766 (coe v0) (coe v4) (coe v2) (coe v3)
                (coe
                   du_addNew_740
                   (coe
                      MAlonzo.Code.Data.List.Base.du_concatMap_246
                      (coe du_refsAt_732 (coe v2)) (coe v3))
                   (coe v3)))
-- Once.LinCore.VCode.Compile.Simplify._.more
d_more_766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> [Integer]
d_more_766 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         eqInt (coe MAlonzo.Code.Data.List.Base.du_length_268 v4)
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v3))
      (coe v3) (coe d_reachN_750 (coe v0) (coe v1) (coe v2) (coe v4))
-- Once.LinCore.VCode.Compile.Simplify.reach
d_reach_770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
d_reach_770 v0 v1 v2
  = coe
      d_reachN_750 (coe v0)
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v2))
      (coe v2)
      (coe
         du_addNew_740 (coe du_refsK_696 (coe v1))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Simplify.refsAll
d_refsAll_776 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer]
d_refsAll_776 ~v0 v1 v2 v3 = du_refsAll_776 v1 v2 v3
du_refsAll_776 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer]
du_refsAll_776 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe du_refsK_696 (coe v0))
      (coe
         MAlonzo.Code.Data.List.Base.du_concatMap_246
         (coe du_refsAt_732 (coe v1)) (coe v2))
-- Once.LinCore.VCode.Compile.Simplify.pureT
d_pureT_784 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_pureT_784 ~v0 v1 = du_pureT_784 v1
du_pureT_784 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_pureT_784 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
           -> coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Sink.du_pureE_364
                (coe
                   MAlonzo.Code.Once.SigOp.Info.du_effect_216
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v2)))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.testK
d_testK_810 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_testK_810 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> coe d_testK'8242'_812 (coe v0) (coe v1) (coe v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.testK′
d_testK'8242'_812 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_testK'8242'_812 v0 v1 v2 v3
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_pureT_784 (coe v2))
                (coe d_testK_810 (coe v0) (coe v4) (coe v3)))
-- Once.LinCore.VCode.Compile.Simplify.defsK
d_defsK_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_defsK_854 ~v0 v1 = du_defsK_854 v1
du_defsK_854 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_defsK_854 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_366 (coe v1))
             (coe du_defsK_854 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.freshσ
d_freshσ_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer -> [Integer] -> [Integer] -> Integer -> Integer
d_freshσ_876 ~v0 v1 v2 v3 v4 v5 = du_freshσ_876 v1 v2 v3 v4 v5
du_freshσ_876 ::
  [Integer] ->
  Integer -> [Integer] -> [Integer] -> Integer -> Integer
du_freshσ_876 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v4 v0)
      (coe addInt (coe v1) (coe v4))
      (coe du_zipσ_592 (coe v2) (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Simplify.ownK
d_ownK_888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_ownK_888 ~v0 v1 v2 = du_ownK_888 v1 v2
du_ownK_888 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_ownK_888 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v2 ->
            eqInt
              (coe du_countN_386 (coe v2) (coe v0))
              (coe du_countN_386 (coe v2) (coe du_usesK_364 (coe v1)))))
      (coe du_defsK_854 (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.movesP
d_movesP_896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_movesP_896 ~v0 v1 v2 v3 = du_movesP_896 v1 v2 v3
du_movesP_896 ::
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_movesP_896 v0 v1 v2
  = case coe v0 of
      [] -> coe v2
      (:) v3 v4
        -> case coe v1 of
             [] -> coe v2
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v3) (coe v5))
                    (coe du_movesP_896 (coe v4) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.disjN
d_disjN_918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_disjN_918 ~v0 v1 v2 = du_disjN_918 v1 v2
du_disjN_918 :: [Integer] -> [Integer] -> Bool
du_disjN_918 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v2 ->
            MAlonzo.Code.Data.Bool.Base.d_not_22
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v2 v0)))
      (coe v1)
-- Once.LinCore.VCode.Compile.Simplify.inlJ
d_inlJ_926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_inlJ_926 v0 v1 v2 ~v3 v4 v5 v6 v7 v8
  = du_inlJ_926 v0 v1 v2 v4 v5 v6 v7 v8
du_inlJ_926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_inlJ_926 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   du_disjN_918
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v8))
                   (coe v6))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      d_testK_810 (coe v0) (coe (4 :: Integer))
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8)))
                   (coe
                      du_ownK_888 (coe v2)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8)))))
             (coe
                du_movesP_896
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v8))
                (coe v6)
                (coe
                   du_renK_560
                   (coe
                      du_freshσ_876
                      (coe
                         du_defsK_854
                         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8)))
                      (coe mulInt (coe v1) (coe addInt (coe (2 :: Integer)) (coe v4)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8))))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      du_disjN_918
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v8))
                      (coe v6))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe
                         eqInt (coe du_countN_386 (coe v5) (coe v3)) (coe (1 :: Integer)))
                      (coe
                         MAlonzo.Code.Data.Bool.Base.d_not_22
                         (coe eqInt (coe v5) (coe v4)))))
                (coe
                   du_movesP_896
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v8))
                   (coe v6)
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8)))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v5)
                   (coe v6)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v5) (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.inlK
d_inlK_958 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_inlK_958 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v7 v8
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v7)
             (coe
                d_inlK_958 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v8))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v7 v8
        -> coe
             du_inlJ_926 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v7)
             (coe v8) (coe du_bodyAt_718 (coe v3) (coe v7))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v7 v8 v9 v10 v11
        -> coe v6
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v7 -> coe v6
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.inlBs
d_inlBs_1030 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_inlBs_1030 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      [] -> coe v7
      (:) v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v6 v5)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v8))
                   (coe
                      d_inlK_958 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8))))
                (coe v8))
             (coe
                d_inlBs_1030 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe addInt (coe (1 :: Integer)) (coe v6)) (coe v9))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.roundU
d_roundU_1060 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_roundU_1060 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         d_inlK_958 (coe v0) (coe v1) (coe v6) (coe v3) (coe v5)
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v3) (coe v2))
      (coe
         d_inlBs_1030 (coe v0) (coe v1) (coe v6) (coe v3) (coe v5) (coe v4)
         (coe (0 :: Integer)) (coe v3))
-- Once.LinCore.VCode.Compile.Simplify.roundRs
d_roundRs_1074 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_roundRs_1074 v0 v1 v2 v3 v4 v5
  = coe
      d_roundU_1060 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe du_usesK_364 (coe v2))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v6 ->
                  coe
                    du_usesK_364
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v6))))
            (coe v3)))
-- Once.LinCore.VCode.Compile.Simplify.roundR
d_roundR_1088 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_roundR_1088 v0 v1 v2 v3 v4
  = coe
      d_roundRs_1074 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe du_refsAll_776 (coe v2) (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Simplify.Facts
d_Facts_1098 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Facts_1098 = erased
-- Once.LinCore.VCode.Compile.Simplify.lookF
d_lookF_1100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Maybe Bool
d_lookF_1100 ~v0 v1 v2 = du_lookF_1100 v1 v2
du_lookF_1100 ::
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Maybe Bool
du_lookF_1100 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v0) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe du_lookF_1100 (coe v0) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.killF
d_killF_1112 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_killF_1112 ~v0 v1 v2 = du_killF_1112 v1 v2
du_killF_1112 ::
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_killF_1112 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v0) (coe v4)) (coe du_killF_1112 (coe v0) (coe v3))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                       (coe du_killF_1112 (coe v0) (coe v3)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.killsF
d_killsF_1124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_killsF_1124 ~v0 v1 v2 = du_killsF_1124 v1 v2
du_killsF_1124 ::
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_killsF_1124 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             du_killsF_1124 (coe v3) (coe du_killF_1112 (coe v2) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.setF
d_setF_1134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Maybe Bool ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_setF_1134 ~v0 v1 v2 v3 = du_setF_1134 v1 v2 v3
du_setF_1134 ::
  Integer ->
  Maybe Bool ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_setF_1134 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v3))
             (coe du_killF_1112 (coe v0) (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_killF_1112 (coe v0) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.stepF
d_stepF_1146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_stepF_1146 ~v0 v1 v2 = du_stepF_1146 v1 v2
du_stepF_1146 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_stepF_1146 v0 v1
  = let v2
          = coe
              du_killsF_1124
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_366 (coe v0))
              (coe v1) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v3 v4
           -> coe
                du_setF_1134 (coe v3) (coe du_lookF_1100 (coe v4) (coe v1))
                (coe v1)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v3 v4
           -> coe
                du_setF_1134 (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                   (coe eqInt (coe v4) (coe (0 :: Integer))))
                (coe v1)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Simplify.bindF
d_bindF_1164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_bindF_1164 ~v0 v1 v2 v3 v4 = du_bindF_1164 v1 v2 v3 v4
du_bindF_1164 ::
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_bindF_1164 v0 v1 v2 v3
  = case coe v0 of
      [] -> coe v3
      (:) v4 v5
        -> case coe v1 of
             [] -> coe v3
             (:) v6 v7
               -> coe
                    du_bindF_1164 (coe v5) (coe v7) (coe v2)
                    (coe
                       du_setF_1134 (coe v4) (coe du_lookF_1100 (coe v6) (coe v2))
                       (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.bindAll
d_bindAll_1192 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_bindAll_1192 ~v0 v1 v2 v3 = du_bindAll_1192 v1 v2 v3
du_bindAll_1192 ::
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_bindAll_1192 v0 v1 v2
  = coe
      du_bindF_1164 (coe v0) (coe v1) (coe v2)
      (coe du_killsF_1124 (coe v0) (coe v2))
-- Once.LinCore.VCode.Compile.Simplify.edgeF
d_edgeF_1200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_edgeF_1200 ~v0 v1 v2 v3 v4 = du_edgeF_1200 v1 v2 v3 v4
du_edgeF_1200 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_edgeF_1200 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v4 v5
        -> coe
             du_edgeF_1200 (coe v0) (coe v1) (coe v5)
             (coe du_stepF_1146 (coe v4) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v4))
             (coe du_bindAll_1192 (coe v1) (coe v5) (coe v3))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v4 v5 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v5))
             (coe
                du_bindAll_1192 (coe v1) (coe v6)
                (coe
                   du_setF_1134 (coe v4)
                   (coe
                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                   (coe v3)))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v0) (coe v7))
                (coe
                   du_bindAll_1192 (coe v1) (coe v8)
                   (coe
                      du_setF_1134 (coe v4)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                      (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v4
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.predIx
d_predIx_1252 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Maybe Integer
d_predIx_1252 ~v0 v1 v2 v3 = du_predIx_1252 v1 v2 v3
du_predIx_1252 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Maybe Integer
du_predIx_1252 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v0
                (coe
                   du_refsK_696
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3))))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1))
             (coe
                du_predIx_1252 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.factsIn
d_factsIn_1266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_factsIn_1266 v0 v1 v2 v3 v4 v5
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> let v6 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   eqInt (coe du_countN_386 (coe v5) (coe v4)) (coe (1 :: Integer)))
                (coe
                   d_factsAt_1268 (coe v0) (coe v6) (coe v2) (coe v3) (coe v4)
                   (coe v5)
                   (coe
                      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                      (\ v7 ->
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v7))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                      (coe du_bodyAt_718 (coe v3) (coe v5))))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Simplify.factsAt
d_factsAt_1268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_factsAt_1268 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v5
         (coe du_refsK_696 (coe v2)))
      (coe
         du_edgeF_1200 (coe v5) (coe v6) (coe v2)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         d_factsPre_1270 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v5) (coe v6)
         (coe du_predIx_1252 (coe v5) (coe (0 :: Integer)) (coe v3)))
-- Once.LinCore.VCode.Compile.Simplify.factsPre
d_factsPre_1270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_factsPre_1270 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v9 ->
                coe
                  du_edgeF_1200 (coe v5) (coe v6)
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v9))
                  (coe
                     d_factsIn_1266 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                     (coe v8)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe du_bodyAt_718 (coe v3) (coe v8))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.thrK
d_thrK_1330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_thrK_1330 ~v0 v1 v2 = du_thrK_1330 v1 v2
du_thrK_1330 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_thrK_1330 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe du_thrK_1330 (coe du_stepF_1146 (coe v2) (coe v0)) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe
             du_thrB_1332 (coe du_lookF_1100 (coe v2) (coe v0)) (coe v2)
             (coe v3) (coe v4) (coe v5) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.thrB
d_thrB_1332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Bool ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_thrB_1332 ~v0 v1 v2 v3 v4 v5 v6 = du_thrB_1332 v1 v2 v3 v4 v5 v6
du_thrB_1332 ::
  Maybe Bool ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_thrB_1332 v0 v1 v2 v3 v4 v5
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> if coe v6
             then coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v2) (coe v3)
             else coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v4) (coe v5)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v1) (coe v2)
             (coe v3) (coe v4) (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.thrBs
d_thrBs_1394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_thrBs_1394 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      [] -> coe v6
      (:) v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v5 v4)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v7))
                   (coe
                      du_thrK_1330
                      (coe
                         d_factsIn_1266 (coe v0) (coe (4 :: Integer)) (coe v1) (coe v2)
                         (coe v3) (coe v5))
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v7))))
                (coe v7))
             (coe
                d_thrBs_1394 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe addInt (coe (1 :: Integer)) (coe v5)) (coe v8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.thrR
d_thrR_1420 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_thrR_1420 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         du_thrK_1330 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe v1))
      (coe
         d_thrBs_1394 (coe v0) (coe v1) (coe v2)
         (coe du_refsAll_776 (coe v1) (coe v2) (coe v3)) (coe v3)
         (coe (0 :: Integer)) (coe v2))
-- Once.LinCore.VCode.Compile.Simplify.thrEB
d_thrEB_1428 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_thrEB_1428 v0 v1
  = coe
      d_thrR_1420 (coe v0)
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))
      (coe
         d_reach_770 (coe v0)
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1))
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))
-- Once.LinCore.VCode.Compile.Simplify.targets
d_targets_1432 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [[Integer]]
d_targets_1432 ~v0 v1 = du_targets_1432 v1
du_targets_1432 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [[Integer]]
du_targets_1432 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe du_refsK_696 (coe v1))
             (coe
                MAlonzo.Code.Data.List.Base.du_map_22
                (coe
                   (\ v3 ->
                      coe
                        du_refsK_696
                        (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3))))
                (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.rounds
d_rounds_1440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_rounds_1440 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                d_next_1456 (coe v0) (coe v1) (coe v4) (coe v3)
                (coe
                   d_thrEB_1428 (coe v0)
                   (coe
                      d_roundR_1088 (coe v0) (coe v1)
                      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
                      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))
                      (coe
                         d_reach_770 (coe v0)
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))))))
-- Once.LinCore.VCode.Compile.Simplify._.next
d_next_1456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_next_1456 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_eqL_766
         (coe du_targets_1432 (coe v3)) (coe du_targets_1432 (coe v4)))
      (coe v4) (coe d_rounds_1440 (coe v0) (coe v1) (coe v2) (coe v4))
-- Once.LinCore.VCode.Compile.Simplify.specT
d_specT_1460 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_specT_1460 ~v0 v1 = du_specT_1460 v1
du_specT_1460 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_specT_1460 v0
  = let v1 = coe du_pureT_784 (coe v0) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.specOK
d_specOK_1474 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_specOK_1474 ~v0 v1 v2 = du_specOK_1474 v1 v2
du_specOK_1474 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_specOK_1474 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
           -> case coe v0 of
                0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> let v5 = subInt (coe v0) (coe (1 :: Integer)) in
                     coe
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe du_specT_1460 (coe v3))
                          (coe du_specOK_1474 (coe v5) (coe v4)))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Simplify.resolveT
d_resolveT_1502 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Bool ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_resolveT_1502 ~v0 v1 v2 v3 v4 v5
  = du_resolveT_1502 v1 v2 v3 v4 v5
du_resolveT_1502 ::
  Maybe Bool ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_resolveT_1502 v0 v1 v2 v3 v4
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> if coe v5
             then coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v1) (coe v2))
             else coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v3) (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.resolveB
d_resolveB_1528 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_resolveB_1528 ~v0 v1 v2 = du_resolveB_1528 v1 v2
du_resolveB_1528 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_resolveB_1528 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v0)
                (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.resolveK
d_resolveK_1536 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_resolveK_1536 ~v0 v1 v2 = du_resolveK_1536 v1 v2
du_resolveK_1536 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_resolveK_1536 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
           -> coe
                du_resolveB_1528 (coe v3)
                (coe
                   du_resolveK_1536 (coe du_stepF_1146 (coe v3) (coe v0)) (coe v4))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
           -> coe
                du_resolveT_1502 (coe du_lookF_1100 (coe v3) (coe v0)) (coe v4)
                (coe v5) (coe v6) (coe v7)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Simplify.specIf
d_specIf_1560 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_specIf_1560 ~v0 v1 v2 v3 = du_specIf_1560 v1 v2 v3
du_specIf_1560 ::
  Bool ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_specIf_1560 v0 v1 v2
  = if coe v0
      then case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 (coe v1)
                       (coe v3))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Compile.Simplify.specBlk
d_specBlk_1572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_specBlk_1572 ~v0 v1 v2 v3 = du_specBlk_1572 v1 v2 v3
du_specBlk_1572 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_specBlk_1572 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             du_specIf_1560
             (coe
                du_specOK_1474 (coe (6 :: Integer))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3))
             (coe
                du_resolveK_1536
                (coe
                   du_bindAll_1192
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3))
                   (coe v1) (coe v0))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.SpecS
d_SpecS_1584 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_SpecS_1584 = erased
-- Once.LinCore.VCode.Compile.Simplify.specE
d_specE_1586 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specE_1586 ~v0 v1 v2 v3 = du_specE_1586 v1 v2 v3
du_specE_1586 ::
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specE_1586 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v4)
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                       (coe addInt (coe (1 :: Integer)) (coe v5)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specI
d_specI_1600 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specI_1600 ~v0 v1 v2 = du_specI_1600 v1 v2
du_specI_1600 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specI_1600 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v0)
                (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specK
d_specK_1608 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specK_1608 ~v0 v1 v2 v3 v4 = du_specK_1608 v1 v2 v3 v4
du_specK_1608 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specK_1608 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v4 v5
        -> coe
             du_specI_1600 (coe v4)
             (coe
                du_specK_1608 (coe v0) (coe du_stepF_1146 (coe v4) (coe v1))
                (coe v5) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v4 v5
        -> coe
             du_specJ_1614
             (coe
                du_specE_1586
                (coe
                   du_specBlk_1572 (coe v1) (coe v5)
                   (coe du_bodyAt_718 (coe v0) (coe v4)))
                (coe v4) (coe v3))
             (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v4 v5 v6 v7 v8
        -> coe
             du_specBr_1610 (coe v0) (coe v4)
             (coe
                du_specE_1586
                (coe
                   du_specBlk_1572
                   (coe
                      du_setF_1134 (coe v4)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                      (coe v1))
                   (coe v6) (coe du_bodyAt_718 (coe v0) (coe v5)))
                (coe v5) (coe v3))
             (coe v6)
             (coe
                du_setF_1134 (coe v4)
                (coe
                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                (coe v1))
             (coe v7) (coe v8)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specBr
d_specBr_1610 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specBr_1610 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_specBr_1610 v1 v2 v3 v4 v5 v6 v7
du_specBr_1610 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specBr_1610 v0 v1 v2 v3 v4 v5 v6
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
        -> coe
             du_specBr2_1612 (coe v1) (coe v7) (coe v3)
             (coe
                du_specE_1586
                (coe
                   du_specBlk_1572 (coe v4) (coe v6)
                   (coe du_bodyAt_718 (coe v0) (coe v5)))
                (coe v5) (coe v8))
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specBr2
d_specBr2_1612 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specBr2_1612 ~v0 v1 v2 v3 v4 v5 = du_specBr2_1612 v1 v2 v3 v4 v5
du_specBr2_1612 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specBr2_1612 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v0) (coe v1)
                (coe v2) (coe v5) (coe v4))
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specJ
d_specJ_1614 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specJ_1614 ~v0 v1 v2 = du_specJ_1614 v1 v2
du_specJ_1614 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specJ_1614 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v2) (coe v1))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.consB
d_consB_1700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consB_1700 ~v0 v1 v2 = du_consB_1700 v1 v2
du_consB_1700 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consB_1700 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specBs
d_specBs_1708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specBs_1708 v0 v1 v2 v3
  = case coe v2 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      (:) v4 v5
        -> coe
             d_specB1_1710 (coe v0) (coe v1) (coe v5)
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v4))
             (coe
                du_specK_1608 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specB1
d_specB1_1710 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specB1_1710 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             du_consB_1700
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 (coe v3)
                (coe v5))
             (coe d_specBs_1708 (coe v0) (coe v1) (coe v2) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specEB2
d_specEB2_1734 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specEB2_1734 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             du_specEB3_1736 (coe v3)
             (coe d_specBs_1708 (coe v0) (coe v2) (coe v2) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specEB3
d_specEB3_1736 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specEB3_1736 ~v0 v1 v2 = du_specEB3_1736 v1 v2
du_specEB3_1736 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specEB3_1736 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v2) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specEB
d_specEB_1752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specEB_1752 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             d_specEB2_1734 (coe v0)
             (coe
                du_specK_1608 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v2)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe MAlonzo.Code.Data.List.Base.du_length_268 v3)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.mentionsI
d_mentionsI_1758 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_mentionsI_1758 ~v0 v1 v2 = du_mentionsI_1758 v1 v2
du_mentionsI_1758 ::
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_mentionsI_1758 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v0
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_364
            (coe v1)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v0
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_366
            (coe v1)))
-- Once.LinCore.VCode.Compile.Simplify.firstMv
d_firstMv_1764 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
d_firstMv_1764 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v4 v5
           -> coe d_firstMvI_1766 (coe v0) (coe v1) (coe v4) (coe v5)
         _ -> coe v3)
-- Once.LinCore.VCode.Compile.Simplify.firstMvI
d_firstMvI_1766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
d_firstMvI_1766 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v1
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_364
                    (coe v2)))
              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
              (coe d_firstMv_1764 (coe v0) (coe v1) (coe v3)) in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v5 v6
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v6) (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v1
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_364
                         (coe v2)))
                   (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                   (coe d_firstMv_1764 (coe v0) (coe v1) (coe v3)))
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.Simplify.cleanTo
d_cleanTo_1792 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_cleanTo_1792 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v5 v6
           -> coe d_cleanToI_1794 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6)
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.Simplify.cleanToI
d_cleanToI_1794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_cleanToI_1794 v0 v1 v2 v3 v4
  = let v5
          = MAlonzo.Code.Data.Bool.Base.d__'8743'__24
              (coe
                 MAlonzo.Code.Data.Bool.Base.d_not_22
                 (coe du_mentionsI_1758 (coe v1) (coe v3)))
              (coe d_cleanTo_1792 (coe v0) (coe v1) (coe v2) (coe v4)) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v6 v7
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v7) (coe v2))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d_not_22
                      (coe du_mentionsI_1758 (coe v1) (coe v3)))
                   (coe d_cleanTo_1792 (coe v0) (coe v1) (coe v2) (coe v4)))
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.Simplify.rmMv
d_rmMv_1828 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_rmMv_1828 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> coe d_rmMvI_1830 (coe v0) (coe v1) (coe v3) (coe v4)
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Simplify.rmMvI
d_rmMvI_1830 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_rmMvI_1830 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
              (coe d_rmMv_1828 (coe v0) (coe v1) (coe v3)) in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v5 v6
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v6) (coe v1)) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
                   (coe d_rmMv_1828 (coe v0) (coe v1) (coe v3)))
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.Simplify.moveOf
d_moveOf_1856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
d_moveOf_1856 ~v0 v1 v2 = du_moveOf_1856 v1 v2
du_moveOf_1856 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
du_moveOf_1856 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
           -> let v5 = coe du_moveOf_1856 (coe v0) (coe v4) in
              coe
                (case coe v3 of
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v6 v7
                     -> coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                          (coe eqInt (coe v7) (coe v0))
                          (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v6))
                          (coe du_moveOf_1856 (coe v0) (coe v4))
                   _ -> coe v5)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Simplify.afterMv
d_afterMv_1858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_afterMv_1858 ~v0 v1 v2 = du_afterMv_1858 v1 v2
du_afterMv_1858 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_afterMv_1858 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> let v4 = coe du_afterMv_1858 (coe v0) (coe v3) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v5 v6
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe eqInt (coe v6) (coe v0)) (coe v3)
                       (coe du_afterMv_1858 (coe v0) (coe v3))
                _ -> coe v4)
      _ -> coe v1
-- Once.LinCore.VCode.Compile.Simplify.oneDef
d_oneDef_1896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Maybe Integer
d_oneDef_1896 ~v0 v1 = du_oneDef_1896 v1
du_oneDef_1896 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Maybe Integer
du_oneDef_1896 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
           -> case coe v4 of
                (:) v5 v6
                  -> case coe v6 of
                       [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5)
                       _ -> coe v1
                _ -> coe v1
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.coalK
d_coalK_1920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_coalK_1920 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> coe
             d_coalI_1922 (coe v0) (coe v1) (coe v3)
             (coe d_coalK_1920 (coe v0) (coe v1) (coe v4))
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Simplify.coalI
d_coalI_1922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_coalI_1922 v0 v1 v2 v3
  = coe
      d_coalD_1924 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe du_oneDef_1896 (coe v2))
-- Once.LinCore.VCode.Compile.Simplify.coalD
d_coalD_1924 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_coalD_1924 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt (coe du_countN_386 (coe v5) (coe v1)) (coe (1 :: Integer)))
             (coe
                d_coalX_1926 (coe v0) (coe v5) (coe v2) (coe v3)
                (coe d_firstMv_1764 (coe v0) (coe v5) (coe v3)))
             (coe
                d_coalW_1928 (coe v0) (coe v1) (coe v5) (coe v2) (coe v3)
                (coe du_moveOf_1856 (coe v5) (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.coalX
d_coalX_1926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_coalX_1926 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_cleanTo_1792 (coe v0) (coe v5) (coe v1) (coe v3))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                (coe
                   du_renI_396
                   (coe
                      (\ v6 ->
                         coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe eqInt (coe v6) (coe v1)) (coe v5) (coe v6)))
                   (coe v2))
                (coe d_rmMv_1828 (coe v0) (coe v1) (coe v3)))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
                (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.coalW
d_coalW_1928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_coalW_1928 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe d_cleanTo_1792 (coe v0) (coe v6) (coe v2) (coe v4))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      eqInt
                      (coe
                         du_countN_386 (coe v2)
                         (coe du_usesK_364 (coe du_afterMv_1858 (coe v2) (coe v4))))
                      (coe (0 :: Integer)))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe
                         eqInt (coe du_countN_386 (coe v2) (coe v1))
                         (coe du_countN_386 (coe v2) (coe du_usesK_364 (coe v4))))
                      (coe
                         MAlonzo.Code.Data.Bool.Base.d_not_22
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v2
                            (coe du_defsK_854 (coe v4)))))))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                (coe
                   du_renI_396
                   (coe
                      (\ v7 ->
                         coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe eqInt (coe v7) (coe v2)) (coe v6) (coe v7)))
                   (coe v3))
                (coe
                   du_renK_560
                   (coe
                      (\ v7 ->
                         coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe eqInt (coe v7) (coe v2)) (coe v6) (coe v7)))
                   (coe d_rmMv_1828 (coe v0) (coe v2) (coe v4))))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v3)
                (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v3)
             (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.coalU
d_coalU_1998 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_coalU_1998 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v1))
      (coe
         d_coalK_1920 (coe v0) (coe v2)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v3 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3))
                 (coe
                    d_coalK_1920 (coe v0) (coe v2)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.coalF
d_coalF_2006 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_coalF_2006 v0 v1
  = coe
      d_coalU_1998 (coe v0) (coe v1)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_usesK_364
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1)))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v2 ->
                  coe
                    du_usesK_364
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1))))
-- Once.LinCore.VCode.Compile.Simplify.below
d_below_2012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Integer
d_below_2012 ~v0 v1 v2 = du_below_2012 v1 v2
du_below_2012 :: [Integer] -> Integer -> Integer
du_below_2012 v0 v1
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             addInt (coe du_below_2012 (coe v3) (coe v1))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe ltInt (coe v2) (coe v1)) (coe (1 :: Integer))
                (coe (0 :: Integer)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.relK
d_relK_2022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_relK_2022 ~v0 v1 v2 = du_relK_2022 v1 v2
du_relK_2022 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_relK_2022 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe du_relK_2022 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v2)
             (coe v0 v3) (coe v4) (coe v0 v5) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.keepBs
d_keepBs_2054 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_keepBs_2054 ~v0 v1 v2 v3 v4 = du_keepBs_2054 v1 v2 v3 v4
du_keepBs_2054 ::
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_keepBs_2054 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v2 v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v4))
                   (coe
                      du_relK_2022 (coe v0)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4))))
                (coe
                   du_keepBs_2054 (coe v0) (coe v1)
                   (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5)))
             (coe
                du_keepBs_2054 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.dropR
d_dropR_2072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_dropR_2072 ~v0 v1 v2 v3 = du_dropR_2072 v1 v2 v3
du_dropR_2072 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_dropR_2072 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_relK_2022 (coe du_below_2012 (coe v2)) (coe v0))
      (coe
         du_keepBs_2054 (coe du_below_2012 (coe v2)) (coe v2)
         (coe (0 :: Integer)) (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.simpEB
d_simpEB_2080 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_simpEB_2080 v0 v1
  = coe
      du_dropR_2072
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))
      (coe
         d_reach_770 (coe v0)
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1))
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))
-- Once.LinCore.VCode.Compile.Simplify.litFs
d_litFs_2084 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_litFs_2084 ~v0 v1 v2 = du_litFs_2084 v1 v2
du_litFs_2084 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_litFs_2084 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0))
      (coe
         du_litK_626 (coe v1)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v2 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2))
                 (coe
                    du_litK_626 (coe v1)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0))
-- Once.LinCore.VCode.Compile.Simplify.litF
d_litF_2092 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_litF_2092 ~v0 v1 = du_litF_2092 v1
du_litF_2092 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_litF_2092 v0
  = coe
      du_litFs_2084 (coe v0)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_usesK_364
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v1 ->
                  coe
                    du_usesK_364
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))))
-- Once.LinCore.VCode.Compile.Simplify.simpH
d_simpH_2098 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_simpH_2098 ~v0 v1 v2 = du_simpH_2098 v1 v2
du_simpH_2098 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_simpH_2098 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0))
-- Once.LinCore.VCode.Compile.Simplify.maxL
d_maxL_2104 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_maxL_2104 ~v0 = du_maxL_2104
du_maxL_2104 :: [Integer] -> Integer
du_maxL_2104
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe MAlonzo.Code.Data.Nat.Base.d__'8852'__208)
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Compile.Simplify.maxK
d_maxK_2106 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_maxK_2106 ~v0 v1 = du_maxK_2106 v1
du_maxK_2106 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_maxK_2106 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
      (coe du_maxL_2104 (coe du_usesK_364 (coe v0)))
      (coe du_maxL_2104 (coe du_defsK_854 (coe v0)))
-- Once.LinCore.VCode.Compile.Simplify.maxF
d_maxF_2110 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_maxF_2110 ~v0 v1 = du_maxF_2110 v1
du_maxF_2110 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_maxF_2110 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
         (coe
            du_maxL_2104
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)))
         (coe
            du_maxK_2106
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0))))
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v1 ->
               MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                 (coe
                    MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                    (coe
                       du_maxL_2104
                       (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v1)))
                    (coe
                       du_maxK_2106
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1))))))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)))
-- Once.LinCore.VCode.Compile.Simplify.simpG
d_simpG_2118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_simpG_2118 v0 v1
  = coe
      du_simpH_2098 (coe v1)
      (coe
         d_simpEB_2080 (coe v0)
         (coe
            d_rounds_1440 (coe v0)
            (coe addInt (coe (1 :: Integer)) (coe du_maxF_2110 (coe v1)))
            (coe
               addInt (coe (1 :: Integer))
               (coe
                  MAlonzo.Code.Data.List.Base.du_length_268
                  (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1))))
            (coe
               d_specEB_1752 (coe v0)
               (coe
                  d_simpEB_2080 (coe v0)
                  (coe
                     d_rounds_1440 (coe v0)
                     (coe addInt (coe (1 :: Integer)) (coe du_maxF_2110 (coe v1)))
                     (coe
                        addInt (coe (1 :: Integer))
                        (coe
                           MAlonzo.Code.Data.List.Base.du_length_268
                           (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1))))
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                        (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1))))))))
-- Once.LinCore.VCode.Compile.Simplify.plainR
d_plainR_2122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_plainR_2122 ~v0 v1 = du_plainR_2122 v1
du_plainR_2122 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_plainR_2122 v0
  = let v1 = coe du_pureT_784 (coe v0) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.skipR
d_skipR_2142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_skipR_2142 ~v0 v1 v2 = du_skipR_2142 v1 v2
du_skipR_2142 ::
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_skipR_2142 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_plainR_2122 (coe v1))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v0
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_364
                  (coe v1))))
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v0
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_366
                  (coe v1)))))
-- Once.LinCore.VCode.Compile.Simplify.consR
d_consR_2148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_consR_2148 ~v0 v1 v2 = du_consR_2148 v1 v2
du_consR_2148 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_consR_2148 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v0)
                (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.readsI
d_readsI_2156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_readsI_2156 ~v0 v1 v2 = du_readsI_2156 v1 v2
du_readsI_2156 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_readsI_2156 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v2)
             (coe v0 v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v2)
             (coe v0 v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v0 v2)
             (coe v3) (coe v0 v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 (coe v2)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v3))
             (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 (coe v2)
             (coe v0 v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 (coe v2)
             (coe v0 v3)
      _ -> coe v1
-- Once.LinCore.VCode.Compile.Simplify.readAs
d_readAs_2204 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_readAs_2204 ~v0 v1 v2 v3 = du_readAs_2204 v1 v2 v3
du_readAs_2204 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_readAs_2204 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v0
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_366
                      (coe v3)))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v1
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_366
                      (coe v3))))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                (coe
                   du_readsI_2156
                   (coe
                      (\ v5 ->
                         coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe eqInt (coe v5) (coe v0)) (coe v1) (coe v5)))
                   (coe v3))
                (coe v4))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                (coe
                   du_readsI_2156
                   (coe
                      (\ v5 ->
                         coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe eqInt (coe v5) (coe v0)) (coe v1) (coe v5)))
                   (coe v3))
                (coe du_readAs_2204 (coe v0) (coe v1) (coe v4)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v3)
             (coe
                MAlonzo.Code.Data.List.Base.du_map_22
                (coe
                   (\ v5 ->
                      coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                        (coe eqInt (coe v5) (coe v0)) (coe v1) (coe v5)))
                (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v3) (coe v0)) (coe v1) (coe v3))
             (coe v4)
             (coe
                MAlonzo.Code.Data.List.Base.du_map_22
                (coe
                   (\ v8 ->
                      coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                        (coe eqInt (coe v8) (coe v0)) (coe v1) (coe v8)))
                (coe v5))
             (coe v6)
             (coe
                MAlonzo.Code.Data.List.Base.du_map_22
                (coe
                   (\ v8 ->
                      coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                        (coe eqInt (coe v8) (coe v0)) (coe v1) (coe v8)))
                (coe v7))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
             (coe
                MAlonzo.Code.Data.List.Base.du_map_22
                (coe
                   (\ v4 ->
                      coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                        (coe eqInt (coe v4) (coe v0)) (coe v1) (coe v4)))
                (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.allocR
d_allocR_2258 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_allocR_2258 ~v0 v1 v2 v3 = du_allocR_2258 v1 v2 v3
du_allocR_2258 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_allocR_2258 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> let v5
                 = coe
                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                     (coe du_skipR_2142 (coe v0) (coe v3))
                     (coe
                        du_consR_2148 (coe v3)
                        (coe du_allocR_2258 (coe v0) (coe v1) (coe v4)))
                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) in
           coe
             (case coe v3 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe eqInt (coe v1) (coe v7))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v6) (coe v0))
                             (coe du_readAs_2204 (coe v6) (coe v0) (coe v4))))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                _ -> coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.lenK
d_lenK_2310 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_lenK_2310 ~v0 v1 = du_lenK_2310 v1
du_lenK_2310 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_lenK_2310 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> coe addInt (coe (1 :: Integer)) (coe du_lenK_2310 (coe v3))
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.reuseN
d_reuseN_2318 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_reuseN_2318 v0 v1 v2
  = case coe v1 of
      0 -> coe v2
      _ -> let v3 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v4 v5
                  -> let v6
                           = coe
                               MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v4)
                               (coe d_reuseN_2318 (coe v0) (coe v3) (coe v5)) in
                     coe
                       (case coe v4 of
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v7 v8
                            -> coe
                                 d_reuseF1_2320 (coe v0) (coe v3) (coe v7) (coe v8) (coe v5)
                                 (coe du_allocR_2258 (coe v7) (coe v8) (coe v5))
                          _ -> coe v6)
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v4 v5 -> coe v2
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v4 v5 v6 v7 v8
                  -> coe v2
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v4 -> coe v2
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v2
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.Simplify.reuseF1
d_reuseF1_2320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_reuseF1_2320 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe d_reuseN_2318 (coe v0) (coe v1) (coe v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 (coe v2)
                (coe v3))
             (coe d_reuseN_2318 (coe v0) (coe v1) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.reuseK
d_reuseK_2380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_reuseK_2380 v0 v1
  = coe
      d_reuseN_2318 (coe v0)
      (coe addInt (coe (1 :: Integer)) (coe du_lenK_2310 (coe v1)))
      (coe v1)
-- Once.LinCore.VCode.Compile.Simplify.reuseF
d_reuseF_2384 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_reuseF_2384 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v1))
      (coe
         d_reuseK_2380 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v2 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2))
                 (coe
                    d_reuseK_2380 (coe v0)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.zfuseK
d_zfuseK_2390 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_zfuseK_2390 ~v0 v1 = du_zfuseK_2390 v1
du_zfuseK_2390 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_zfuseK_2390 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> let v3
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
                     (coe du_zfuseK_2390 (coe v2)) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v4 v5
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v6 v7
                         -> case coe v6 of
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v8 v9
                                -> coe
                                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                     (coe eqInt (coe v4) (coe v9))
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                        (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                           (coe
                                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106
                                              (coe v8) (coe v5))
                                           (coe du_zfuseK_2390 (coe v7))))
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                        (coe v1) (coe du_zfuseK_2390 (coe v2)))
                              _ -> coe v3
                       _ -> coe v3
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v4 v5
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v6 v7 v8 v9 v10
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                              (coe eqInt (coe v4) (coe v6))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v5)
                                    (coe v9) (coe v10) (coe v7) (coe v8)))
                              (coe v0)
                       _ -> coe v3
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2 -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1 -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.zfuseF
d_zfuseF_2436 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_zfuseF_2436 ~v0 v1 = du_zfuseF_2436 v1
du_zfuseF_2436 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_zfuseF_2436 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0))
      (coe
         du_zfuseK_2390
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v1 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v1))
                 (coe
                    du_zfuseK_2390
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1)))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0))
-- Once.LinCore.VCode.Compile.Simplify.simpF
d_simpF_2442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_simpF_2442 v0 v1
  = coe d_simpG_2118 (coe v0) (coe du_litF_2092 (coe v1))

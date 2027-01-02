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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc where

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
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.Alloc._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Alloc._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Alloc._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Alloc._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Alloc._.VBlock.body
d_body_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VBlock.params
d_params_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.arms
d_arms_274 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_arms_274 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.blocks
d_blocks_276 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_276 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.entry
d_entry_278 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_278 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.frame
d_frame_280 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_280 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.name
d_name_282 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_282 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.params
d_params_284 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_284 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.retw
d_retw_286 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_286 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.memN
d_memN_342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Bool
d_memN_342 ~v0 v1 = du_memN_342 v1
du_memN_342 :: Integer -> [Integer] -> Bool
du_memN_342 v0
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_any_14 (coe eqInt (coe v0))
-- Once.LinCore.VCode.Compile.Alloc.unionN
d_unionN_348 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_unionN_348 ~v0 v1 v2 = du_unionN_348 v1 v2
du_unionN_348 :: [Integer] -> [Integer] -> [Integer]
du_unionN_348 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v2 v3 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe du_memN_342 v2 v3) (coe v3)
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v3))))
      (coe v1) (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.minusN
d_minusN_358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_minusN_358 ~v0 v1 v2 = du_minusN_358 v1 v2
du_minusN_358 :: [Integer] -> [Integer] -> [Integer]
du_minusN_358 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (\ v2 ->
         MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_342 v2 v1))
      v0
-- Once.LinCore.VCode.Compile.Alloc.useI
d_useI_366 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_useI_366 ~v0 v1 = du_useI_366 v1
du_useI_366 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_useI_366 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v1 v2 v3 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v1 v2 v3
        -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v1 v2 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfits_170
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vroom_174 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vkeep_178 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v1 v2 v3
        -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.defI
d_defI_368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_defI_368 ~v0 v1 = du_defI_368 v1
du_defI_368 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_defI_368 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v1 v2 v3 -> coe v3
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v1 v2 v3
        -> coe v3
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v1 v2 v3 v4
        -> coe v4
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfits_170
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vroom_174 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vkeep_178 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v1 v2 v3
        -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.copyOf
d_copyOf_590 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_copyOf_590 ~v0 v1 = du_copyOf_590 v1
du_copyOf_590 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_copyOf_590 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Alloc.Edges
d_Edges_598 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Edges_598 = erased
-- Once.LinCore.VCode.Compile.Alloc.pairs
d_pairs_600 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairs_600 ~v0 v1 v2 = du_pairs_600 v1 v2
du_pairs_600 ::
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairs_600 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Data.List.Base.du_concatMap_246
              (coe
                 (\ v3 ->
                    coe
                      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                      (coe eqInt (coe v2) (coe v3))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                      (coe
                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3))
                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
              (coe v1)))
      (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.Writes
d_Writes_610 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Writes_610 = erased
-- Once.LinCore.VCode.Compile.Alloc.none
d_none_612 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_none_612 ~v0 ~v1 ~v2 = du_none_612
du_none_612 :: Integer
du_none_612 = coe (0 :: Integer)
-- Once.LinCore.VCode.Compile.Alloc.put
d_put_614 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_put_614 ~v0 v1 v2 v3 = du_put_614 v1 v2 v3
du_put_614 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_put_614 v0 v1 v2
  = case coe v2 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v1))
             (coe v2)
      (:) v3 v4
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v5) (coe v0))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                          (coe MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe v6) (coe v1)))
                       (coe v4))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                       (coe du_put_614 (coe v0) (coe v1) (coe v4)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.raise
d_raise_630 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_raise_630 ~v0 v1 v2 v3 = du_raise_630 v1 v2 v3
du_raise_630 ::
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_raise_630 v0 v1 v2
  = case coe v1 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             du_put_614 (coe v3) (coe v0)
             (coe du_raise_630 (coe v0) (coe v4) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Walk.jlive
d_jlive_652 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
d_jlive_652 ~v0 ~v1 v2 v3 v4 v5 = du_jlive_652 v2 v3 v4 v5
du_jlive_652 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
du_jlive_652 v0 v1 v2 v3
  = coe
      du_unionN_348 (coe v3) (coe du_minusN_358 (coe v0 v2) (coe v1 v2))
-- Once.LinCore.VCode.Compile.Alloc.Walk.walkI
d_walkI_658 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walkI_658 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_walkI_658 v4 v5 v6
du_walkI_658 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walkI_658 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       du_unionN_348 (coe du_useI_366 (coe v1))
                       (coe du_minusN_358 (coe v3) (coe du_defI_368 (coe v1))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32
                          (coe
                             du_pairs_600 (coe du_defI_368 (coe v1))
                             (coe du_minusN_358 (coe v3) (coe du_copyOf_590 (coe v1))))
                          (coe
                             MAlonzo.Code.Data.List.Base.du__'43''43'__32
                             (coe
                                du_pairs_600 (coe du_defI_368 (coe v1)) (coe du_defI_368 (coe v1)))
                             (coe v5)))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                          (coe eqInt (coe v0) (coe (0 :: Integer))) (coe v6)
                          (coe
                             du_raise_630 (coe v0)
                             (coe du_minusN_358 (coe v3) (coe du_defI_368 (coe v1))) (coe v6))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Walk.walkQ
d_walkQ_670 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walkQ_670 ~v0 v1 v2 v3 v4 v5 = du_walkQ_670 v1 v2 v3 v4 v5
du_walkQ_670 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walkQ_670 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v5 v6
        -> coe
             du_walkI_658 (coe v3) (coe v5)
             (coe
                du_walkQ_670 (coe v0) (coe v1) (coe v2)
                (coe
                   v0 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5)) v6)
                (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_jlive_652 (coe v1) (coe v2) (coe v5) (coe v6))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v5 v6 v7 v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_unionN_348
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   du_unionN_348
                   (coe du_jlive_652 (coe v1) (coe v2) (coe v6) (coe v7))
                   (coe du_jlive_652 (coe v1) (coe v2) (coe v8) (coe v9))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Walk.walk3
d_walk3_702 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walk3_702 ~v0 v1 v2 v3 v4 = du_walk3_702 v1 v2 v3 v4
du_walk3_702 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walk3_702 v0 v1 v2 v3
  = coe
      du_walkQ_670 (coe v0) (coe v1) (coe v2)
      (coe v0 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) v3)
      (coe v3)
-- Once.LinCore.VCode.Compile.Alloc.Walk.walk
d_walk_706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walk_706 ~v0 v1 v2 v3 v4 = du_walk_706 v1 v2 v3 v4
du_walk_706 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walk_706 v0 v1 v2 v3
  = coe
      du_liveOf_714
      (coe du_walk3_702 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.LinCore.VCode.Compile.Alloc.Walk._.liveOf
d_liveOf_714 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_liveOf_714 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_liveOf_714 v5
du_liveOf_714 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_liveOf_714 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Walk.cross
d_cross_720 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_cross_720 ~v0 v1 v2 v3 v4 = du_cross_720 v1 v2 v3 v4
du_cross_720 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_cross_720 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe du_walk3_702 (coe v0) (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Compile.Alloc.blockAt
d_blockAt_724 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_blockAt_724 ~v0 v1 v2 = du_blockAt_724 v1 v2
du_blockAt_724 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_blockAt_724 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_blockAt_724 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.lookupL
d_lookupL_738 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [[Integer]] -> Integer -> [Integer]
d_lookupL_738 ~v0 v1 v2 = du_lookupL_738 v1 v2
du_lookupL_738 :: [[Integer]] -> Integer -> [Integer]
du_lookupL_738 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe v2
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_lookupL_738 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.paramsOf
d_paramsOf_752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
d_paramsOf_752 ~v0 v1 v2 = du_paramsOf_752 v1 v2
du_paramsOf_752 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
du_paramsOf_752 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe du_blockAt_724 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.eqN
d_eqN_758 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_eqN_758 ~v0 v1 v2 = du_eqN_758 v1 v2
du_eqN_758 :: [Integer] -> [Integer] -> Bool
du_eqN_758 v0 v1
  = case coe v0 of
      []
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             (:) v2 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v2 v3
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe eqInt (coe v2) (coe v4)) (coe du_eqN_758 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.eqL
d_eqL_768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [[Integer]] -> [[Integer]] -> Bool
d_eqL_768 ~v0 v1 v2 = du_eqL_768 v1 v2
du_eqL_768 :: [[Integer]] -> [[Integer]] -> Bool
du_eqL_768 v0 v1
  = case coe v0 of
      []
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             (:) v2 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v2 v3
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe du_eqN_758 (coe v2) (coe v4))
                    (coe du_eqL_768 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.liveIns
d_liveIns_778 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [[Integer]] -> [[Integer]]
d_liveIns_778 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                du_nextOr_794 (coe v0) (coe v1) (coe v4) (coe v3)
                (coe
                   MAlonzo.Code.Data.List.Base.du_map_22
                   (coe
                      (\ v5 ->
                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                           (coe
                              du_walk_706 (\ v6 v7 -> coe du_none_612)
                              (coe du_lookupL_738 (coe v3)) (coe du_paramsOf_752 (coe v1))
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v5)))))
                   (coe v1)))
-- Once.LinCore.VCode.Compile.Alloc._.nextOr
d_nextOr_794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  [[Integer]] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [[Integer]] -> [[Integer]] -> [[Integer]]
d_nextOr_794 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7
  = du_nextOr_794 v0 v4 v5 v6 v7
du_nextOr_794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [[Integer]] -> [[Integer]] -> [[Integer]]
du_nextOr_794 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_eqL_768 (coe v3) (coe v4)) (coe v4)
      (coe d_liveIns_778 (coe v0) (coe v1) (coe v2) (coe v4))
-- Once.LinCore.VCode.Compile.Alloc.copyPair
d_copyPair_806 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_copyPair_806 ~v0 v1 = du_copyPair_806 v1
du_copyPair_806 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_copyPair_806 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
           -> case coe v3 of
                (:) v5 v6
                  -> case coe v4 of
                       (:) v7 v8
                         -> case coe v8 of
                              []
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7)
                                        (coe v5))
                                     (coe v8)
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Alloc.zipP
d_zipP_822 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_zipP_822 ~v0 v1 v2 = du_zipP_822 v1 v2
du_zipP_822 ::
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_zipP_822 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             [] -> coe v1
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v4))
                    (coe du_zipP_822 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.movesC
d_movesC_838 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_movesC_838 ~v0 v1 v2 = du_movesC_838 v1 v2
du_movesC_838 ::
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_movesC_838 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_copyPair_806 (coe v2))
             (coe du_movesC_838 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe du_zipP_822 (coe v3) (coe v0 v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_zipP_822 (coe v4) (coe v0 v3))
             (coe du_zipP_822 (coe v6) (coe v0 v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.namesC
d_namesC_870 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_namesC_870 ~v0 v1 = du_namesC_870 v1
du_namesC_870 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_namesC_870 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe
             du_unionN_348 (coe du_useI_366 (coe v1))
             (coe
                du_unionN_348 (coe du_defI_368 (coe v1))
                (coe du_namesC_870 (coe v2)))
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
-- Once.LinCore.VCode.Compile.Alloc.Graph
d_Graph_892 a0 = ()
data T_Graph_892
  = C_graph_910 [Integer] [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
                [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
                [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
-- Once.LinCore.VCode.Compile.Alloc.Graph.names
d_names_902 :: T_Graph_892 -> [Integer]
d_names_902 v0
  = case coe v0 of
      C_graph_910 v1 v2 v3 v4 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.confl
d_confl_904 ::
  T_Graph_892 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_confl_904 v0
  = case coe v0 of
      C_graph_910 v1 v2 v3 v4 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.moves
d_moves_906 ::
  T_Graph_892 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_moves_906 v0
  = case coe v0 of
      C_graph_910 v1 v2 v3 v4 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.cross
d_cross_908 ::
  T_Graph_892 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_cross_908 v0
  = case coe v0 of
      C_graph_910 v1 v2 v3 v4 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.blkG
d_blkG_912 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blkG_912 ~v0 v1 v2 v3 v4 = du_blkG_912 v1 v2 v3 v4
du_blkG_912 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_blkG_912 v0 v1 v2 v3
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v3))
      (:) v4 v5
        -> coe
             du_blkStep_934 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe
                du_walk_706 (\ v6 v7 -> coe du_none_612) (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4)))
             (coe
                du_blkG_912 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc._.blkStep
d_blkStep_934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blkStep_934 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10 v11
  = du_blkStep_934 v6 v7 v8 v9 v10 v11
du_blkStep_934 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_blkStep_934 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> case coe v9 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_pairs_600
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3))
                                 (coe v0 v2))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_pairs_600
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220
                                       (coe v3)))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v7)
                                    (coe v8))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_movesC_838 (coe v1)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))
                                 (coe v10))
                              (coe
                                 du_unionN_348
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3))
                                 (coe
                                    du_unionN_348
                                    (coe
                                       du_namesC_870
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222
                                          (coe v3)))
                                    (coe v11))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.livesF
d_livesF_952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [[Integer]]
d_livesF_952 v0 v1
  = coe
      d_liveIns_778 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1))
      (coe
         addInt
         (coe
            addInt (coe (2 :: Integer))
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1))))
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1))))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe (\ v2 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1)))
-- Once.LinCore.VCode.Compile.Alloc.both
d_both_960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_both_960 ~v0 v1 v2 = du_both_960 v1 v2
du_both_960 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_both_960 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    du_put_614 (coe v4) (coe v5) (coe du_both_960 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.graphOf
d_graphOf_972 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> T_Graph_892
d_graphOf_972 v0 v1 v2
  = coe
      du_graphL_1012 (coe v1) (coe v2)
      (coe d_livesF_952 (coe v0) (coe v2))
-- Once.LinCore.VCode.Compile.Alloc._.graphW
d_graphW_982 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Graph_892
d_graphW_982 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_graphW_982 v1 v3 v4 v5 v6 v7
du_graphW_982 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Graph_892
du_graphW_982 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> case coe v9 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                      -> coe
                           C_graph_910
                           (coe
                              du_unionN_348
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v1))
                              (coe
                                 du_unionN_348
                                 (coe
                                    du_namesC_870
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v1)))
                                 (coe v11)))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_pairs_600
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v1))
                                 (coe v6))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_pairs_600
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v1))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250
                                       (coe v1)))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v7)
                                    (coe v8))))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_movesC_838 (coe v3)
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v1)))
                              (coe v10))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_foldr_216
                              (coe
                                 (\ v12 ->
                                    coe
                                      du_both_960
                                      (coe
                                         du_cross_720 (coe v0) (coe v2) (coe v3)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222
                                            (coe v12)))))
                              (coe
                                 du_cross_720 (coe v0) (coe v2) (coe v3)
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v1)))
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc._.graphP
d_graphP_1004 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> [Integer]) -> (Integer -> [Integer]) -> T_Graph_892
d_graphP_1004 ~v0 v1 ~v2 v3 v4 v5 = du_graphP_1004 v1 v3 v4 v5
du_graphP_1004 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> [Integer]) -> (Integer -> [Integer]) -> T_Graph_892
du_graphP_1004 v0 v1 v2 v3
  = coe
      du_graphW_982 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         du_walk_706 (\ v4 v5 -> coe du_none_612) (coe v2) (coe v3)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v1)))
      (coe
         du_blkG_912 (coe v2) (coe v3) (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1)))
-- Once.LinCore.VCode.Compile.Alloc._.graphL
d_graphL_1012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [[Integer]] -> T_Graph_892
d_graphL_1012 ~v0 v1 ~v2 v3 v4 = du_graphL_1012 v1 v3 v4
du_graphL_1012 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [[Integer]] -> T_Graph_892
du_graphL_1012 v0 v1 v2
  = coe
      du_graphP_1004 (coe v0) (coe v1) (coe du_lookupL_738 (coe v2))
      (coe
         du_paramsOf_752
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1)))
-- Once.LinCore.VCode.Compile.Alloc.Col
d_Col_1018 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Col_1018 = erased
-- Once.LinCore.VCode.Compile.Alloc.colOf
d_colOf_1020 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe Integer
d_colOf_1020 ~v0 v1 v2 = du_colOf_1020 v1 v2
du_colOf_1020 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe Integer
du_colOf_1020 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v4) (coe v1))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe du_colOf_1020 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.ends
d_ends_1032 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
d_ends_1032 ~v0 v1 v2 = du_ends_1032 v1 v2
du_ends_1032 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
du_ends_1032 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe
                 eqInt (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                 (coe v1))
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
              (coe
                 MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                 (coe
                    eqInt (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
                    (coe v1))
                 (coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.colours
d_colours_1040 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Integer] -> [Integer]
d_colours_1040 ~v0 v1 v2 = du_colours_1040 v1 v2
du_colours_1040 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Integer] -> [Integer]
du_colours_1040 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v4 ->
                coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                  (coe du_colours_1040 (coe v0) (coe v3)))
             (coe du_colours_1040 (coe v0) (coe v3))
             (coe du_colOf_1020 (coe v0) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.leastFree
d_leastFree_1052 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_leastFree_1052 ~v0 v1 = du_leastFree_1052 v1
du_leastFree_1052 :: [Integer] -> Integer
du_leastFree_1052 v0
  = coe
      du_go_1060 (coe v0) (coe (0 :: Integer))
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v0))
-- Once.LinCore.VCode.Compile.Alloc._.go
d_go_1060 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Integer -> Integer
d_go_1060 ~v0 v1 v2 v3 = du_go_1060 v1 v2 v3
du_go_1060 :: [Integer] -> Integer -> Integer -> Integer
du_go_1060 v0 v1 v2
  = case coe v2 of
      0 -> coe v1
      _ -> let v3 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_memN_342 v1 v0)
                (coe
                   du_go_1060 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                   (coe v3))
                (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.pickFree
d_pickFree_1068 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> [Integer] -> Integer
d_pickFree_1068 ~v0 v1 v2 v3 = du_pickFree_1068 v1 v2 v3
du_pickFree_1068 :: Integer -> [Integer] -> [Integer] -> Integer
du_pickFree_1068 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         ltInt
         (coe
            du_leastFree_1052
            (coe
               MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v1) (coe v2)))
         (coe v0))
      (coe
         du_leastFree_1052
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v1) (coe v2)))
      (coe du_leastFree_1052 (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.pick
d_pick_1076 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> [Integer] -> [Integer] -> Integer
d_pick_1076 ~v0 v1 v2 v3 v4 = du_pick_1076 v1 v2 v3 v4
du_pick_1076 ::
  Integer -> [Integer] -> [Integer] -> [Integer] -> Integer
du_pick_1076 v0 v1 v2 v3
  = coe
      du_first_1090 (coe v1)
      (coe
         MAlonzo.Code.Data.List.Base.du_filter'7495'_674
         (\ v4 -> ltInt (coe v4) (coe v0)) v3)
      (coe
         du_free_1100 (coe v0) (coe v1) (coe v3)
         (coe du_pickFree_1068 (coe v0) (coe v1) (coe v2)))
-- Once.LinCore.VCode.Compile.Alloc._.first
d_first_1090 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [Integer] -> [Integer] -> [Integer] -> Integer -> Integer
d_first_1090 ~v0 ~v1 v2 ~v3 ~v4 v5 v6 = du_first_1090 v2 v5 v6
du_first_1090 :: [Integer] -> [Integer] -> Integer -> Integer
du_first_1090 v0 v1 v2
  = case coe v1 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_memN_342 v3 v0)
             (coe du_first_1090 (coe v0) (coe v4) (coe v2)) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc._.free
d_free_1100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] -> [Integer] -> [Integer] -> Integer -> Integer
d_free_1100 ~v0 v1 v2 ~v3 v4 v5 = du_free_1100 v1 v2 v4 v5
du_free_1100 ::
  Integer -> [Integer] -> [Integer] -> Integer -> Integer
du_free_1100 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe ltInt (coe v3) (coe v0)) (coe v3)
      (coe du_first_1090 (coe v1) (coe v2) (coe v3))
-- Once.LinCore.VCode.Compile.Alloc.wantM
d_wantM_1106 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_892 -> [Integer] -> Integer -> [Integer]
d_wantM_1106 ~v0 v1 v2 v3 v4 = du_wantM_1106 v1 v2 v3 v4
du_wantM_1106 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_892 -> [Integer] -> Integer -> [Integer]
du_wantM_1106 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_memN_342 v3 v2)
      (coe
         MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
         (\ v4 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            du_colours_1040 (coe v0)
            (coe du_ends_1032 (coe d_moves_906 (coe v1)) (coe v3)))
         (coe du_colOf_1020 (coe v0) (coe v3)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Compile.Alloc.wanted
d_wanted_1118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_892 -> [Integer] -> Integer -> [Integer]
d_wanted_1118 ~v0 v1 v2 v3 v4 = du_wanted_1118 v1 v2 v3 v4
du_wanted_1118 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_892 -> [Integer] -> Integer -> [Integer]
du_wanted_1118 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe du_wantM_1106 (coe v0) (coe v1) (coe v2))
      (coe du_ends_1032 (coe d_confl_904 (coe v1)) (coe v3))
-- Once.LinCore.VCode.Compile.Alloc.argBase
d_argBase_1128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer
d_argBase_1128 ~v0 = du_argBase_1128
du_argBase_1128 :: Integer
du_argBase_1128 = coe (1 :: Integer)
-- Once.LinCore.VCode.Compile.Alloc.wishes
d_wishes_1130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_wishes_1130 ~v0 v1 v2 = du_wishes_1130 v1 v2
du_wishes_1130 ::
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_wishes_1130 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v0))
             (coe
                du_wishes_1130 (coe addInt (coe (1 :: Integer)) (coe v0)) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.wishI
d_wishI_1140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_wishI_1140 ~v0 v1 = du_wishI_1140 v1
du_wishI_1140 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_wishI_1140 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v2 v3 v4
           -> coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe du_wishes_1130 (coe du_argBase_1128) (coe v3))
                (coe du_wishes_1130 (coe (0 :: Integer)) (coe v4))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v2 v3 v4 v5
           -> coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe du_wishes_1130 (coe du_argBase_1128) (coe v4))
                (coe du_wishes_1130 (coe (0 :: Integer)) (coe v5))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v2 v3 v4
           -> coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe du_wishes_1130 (coe du_argBase_1128) (coe v3))
                (coe du_wishes_1130 (coe (0 :: Integer)) (coe v4))
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Alloc.wishK
d_wishK_1164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_wishK_1164 ~v0 v1 = du_wishK_1164 v1
du_wishK_1164 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_wishK_1164 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_wishI_1140 (coe v1)) (coe du_wishK_1164 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe du_wishes_1130 (coe (0 :: Integer)) (coe v1)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.flowK
d_flowK_1186 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_flowK_1186 ~v0 v1 v2 = du_flowK_1186 v1 v2
du_flowK_1186 ::
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_flowK_1186 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.List.Base.du_map_22
                (coe
                   (\ v4 ->
                      coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                        (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4))
                        (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v4))))
                (coe du_copyPair_806 (coe v2)))
             (coe du_flowK_1186 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe du_zipP_822 (coe v3) (coe v0 v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_zipP_822 (coe v4) (coe v0 v3))
             (coe du_zipP_822 (coe v6) (coe v0 v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.from
d_from_1220 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
d_from_1220 ~v0 v1 v2 = du_from_1220 v1 v2
du_from_1220 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
du_from_1220 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v4) (coe v1))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5)
                       (coe du_from_1220 (coe v3) (coe v1)))
                    (coe du_from_1220 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.wishOf
d_wishOf_1232 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Integer -> [Integer]
d_wishOf_1232 ~v0 v1 v2 v3 v4 = du_wishOf_1232 v1 v2 v3 v4
du_wishOf_1232 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Integer -> [Integer]
du_wishOf_1232 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe du_from_1220 (coe v0) (coe v3)
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe du_from_1220 (coe v0) (coe v3))
                (coe
                   MAlonzo.Code.Data.List.Base.du_concatMap_246
                   (coe du_wishOf_1232 (coe v0) (coe v1) (coe v4))
                   (coe du_from_1220 (coe v1) (coe v3))))
-- Once.LinCore.VCode.Compile.Alloc.wishF
d_wishF_1248 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> [Integer]
d_wishF_1248 ~v0 v1 = du_wishF_1248 v1
du_wishF_1248 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> [Integer]
du_wishF_1248 v0
  = coe
      du_wishOf_1232
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_wishes_1130 (coe du_argBase_1128)
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               du_wishK_1164
               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)))
            (coe
               MAlonzo.Code.Data.List.Base.du_concatMap_246
               (coe
                  (\ v1 ->
                     coe
                       du_wishK_1164
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1))))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)))))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_flowK_1186
            (coe
               du_paramsOf_752
               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)))
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v1 ->
                  coe
                    du_flowK_1186
                    (coe
                       du_paramsOf_752
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)))
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0))))
      (coe (3 :: Integer))
-- Once.LinCore.VCode.Compile.Alloc.wishedBy
d_wishedBy_1256 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_892 -> (Integer -> [Integer]) -> Integer -> [Integer]
d_wishedBy_1256 ~v0 v1 v2 v3 v4 = du_wishedBy_1256 v1 v2 v3 v4
du_wishedBy_1256 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_892 -> (Integer -> [Integer]) -> Integer -> [Integer]
du_wishedBy_1256 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246 (coe v2)
      (coe
         MAlonzo.Code.Data.List.Base.du_filter'7495'_674
         (\ v4 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
              (\ v5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
              (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
              (coe du_colOf_1020 (coe v0) (coe v4)))
         (coe du_ends_1032 (coe d_confl_904 (coe v1)) (coe v3)))
-- Once.LinCore.VCode.Compile.Alloc.allIn
d_allIn_1270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_allIn_1270 ~v0 v1 v2 = du_allIn_1270 v1 v2
du_allIn_1270 :: [Integer] -> [Integer] -> Bool
du_allIn_1270 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24 (coe du_memN_342 v2 v1)
             (coe du_allIn_1270 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.freeAvoid
d_freeAvoid_1280 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_892 ->
  (Integer -> [Integer]) ->
  [Integer] -> [Integer] -> Integer -> [Integer]
d_freeAvoid_1280 ~v0 v1 v2 v3 v4 v5 v6
  = du_freeAvoid_1280 v1 v2 v3 v4 v5 v6
du_freeAvoid_1280 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_892 ->
  (Integer -> [Integer]) ->
  [Integer] -> [Integer] -> Integer -> [Integer]
du_freeAvoid_1280 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe du_allIn_1270 (coe v2 v5) (coe v4))
         (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_342 v5 v3)))
      (coe du_wishedBy_1256 (coe v0) (coe v1) (coe v2) (coe v5))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Compile.Alloc.colourAll
d_colourAll_1294 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  T_Graph_892 ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_colourAll_1294 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_colourAll_1294 v1 v2 v3 v4 v5 v6 v7
du_colourAll_1294 ::
  Integer ->
  T_Graph_892 ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_colourAll_1294 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      [] -> coe v6
      (:) v7 v8
        -> coe
             du_colourAll_1294 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v8)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7)
                   (coe
                      du_pick_1076 (coe v0)
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe
                            du_colours_1040 (coe v6)
                            (coe du_ends_1032 (coe d_confl_904 (coe v1)) (coe v7)))
                         (coe
                            MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                            (\ v9 ->
                               coe
                                 MAlonzo.Code.Data.List.Base.d_upTo_402
                                 (MAlonzo.Code.Data.Nat.Base.d__'8851'__236 (coe v9) (coe v0)))
                            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                            (coe du_colOf_1020 (coe d_cross_908 (coe v1)) (coe v7))))
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe du_wanted_1118 (coe v6) (coe v1) (coe v4) (coe v7))
                         (coe
                            du_freeAvoid_1280 (coe v6) (coe v1) (coe v2) (coe v3)
                            (coe
                               MAlonzo.Code.Data.List.Base.du__'43''43'__32
                               (coe
                                  du_colours_1040 (coe v6)
                                  (coe du_ends_1032 (coe d_confl_904 (coe v1)) (coe v7)))
                               (coe
                                  MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                                  (\ v9 ->
                                     coe
                                       MAlonzo.Code.Data.List.Base.d_upTo_402
                                       (MAlonzo.Code.Data.Nat.Base.d__'8851'__236
                                          (coe v9) (coe v0)))
                                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                  (coe du_colOf_1020 (coe d_cross_908 (coe v1)) (coe v7))))
                            (coe v7)))
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe
                            du_colours_1040 (coe v6)
                            (coe
                               MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                               (\ v9 -> coe du_memN_342 v9 v3)
                               (coe du_ends_1032 (coe d_moves_906 (coe v1)) (coe v7))))
                         (coe
                            MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v2 v7)
                            (coe
                               du_colours_1040 (coe v6)
                               (coe du_ends_1032 (coe d_moves_906 (coe v1)) (coe v7)))))))
                (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.succsC
d_succsC_1332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_succsC_1332 ~v0 v1 = du_succsC_1332 v1
du_succsC_1332 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_succsC_1332 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe du_succsC_1332 (coe v2)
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
-- Once.LinCore.VCode.Compile.Alloc.succsOf
d_succsOf_1354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
d_succsOf_1354 ~v0 v1 v2 = du_succsOf_1354 v1 v2
du_succsOf_1354 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
du_succsOf_1354 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         coe
           du_succsC_1332
           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe du_blockAt_724 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.passed
d_passed_1362 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_passed_1362 ~v0 v1 v2 v3 = du_passed_1362 v1 v2 v3
du_passed_1362 ::
  [Integer] ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_passed_1362 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (\ v3 ->
         MAlonzo.Code.Data.Bool.Base.d__'8744'__30
           (coe
              MAlonzo.Code.Data.Bool.Base.d_not_22
              (coe
                 eqInt (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))))
           (coe
              du_memN_342 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
              v0))
      (coe du_zipP_822 (coe v2) (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.defsC
d_defsC_1372 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_defsC_1372 ~v0 v1 = du_defsC_1372 v1
du_defsC_1372 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_defsC_1372 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe du_defI_368 (coe v2)) (coe du_defsC_1372 (coe v3))
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Alloc.defsIn
d_defsIn_1380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> Integer -> [Integer]
d_defsIn_1380 ~v0 v1 v2 v3 = du_defsIn_1380 v1 v2 v3
du_defsIn_1380 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> Integer -> [Integer]
du_defsIn_1380 v0 v1 v2
  = coe du_go_1392 (coe v1) (coe v2) (coe (0 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.go
d_go_1392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
d_go_1392 ~v0 ~v1 v2 v3 v4 v5 = du_go_1392 v2 v3 v4 v5
du_go_1392 ::
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
du_go_1392 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v0) (coe v2))
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v2) (coe v1)))
                (coe
                   du_defsC_1372
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                du_go_1392 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backE
d_backE_1402 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backE_1402 ~v0 v1 v2 v3 v4 v5 v6
  = du_backE_1402 v1 v2 v3 v4 v5 v6
du_backE_1402 ::
  (Integer -> Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backE_1402 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v4) (coe v3))
      (coe
         du_carried_1420
         (coe du_passed_1362 (coe v0 v4 v3) (coe v2 v4) (coe v5)))
      (coe
         du_onTo_1424 (coe v0) (coe v2) (coe v4) (coe v5)
         (coe
            MAlonzo.Code.Data.List.Base.du_filter'7495'_674
            (\ v6 ->
               MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v6) (coe v3))
            (coe v1 v4)))
-- Once.LinCore.VCode.Compile.Alloc._.carried
d_carried_1420 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_carried_1420 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_carried_1420 v7
du_carried_1420 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_carried_1420 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe (\ v1 -> MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))
         (coe v0))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe (\ v1 -> MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1)))
         (coe v0))
-- Once.LinCore.VCode.Compile.Alloc._.onTo
d_onTo_1424 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_onTo_1424 ~v0 v1 ~v2 v3 ~v4 v5 v6 v7
  = du_onTo_1424 v1 v3 v5 v6 v7
du_onTo_1424 ::
  (Integer -> Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_onTo_1424 v0 v1 v2 v3 v4
  = case coe v4 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v4)
      (:) v5 v6
        -> coe
             du_carried_1420
             (coe
                du_passed_1362
                (coe
                   v0
                   (coe
                      MAlonzo.Code.Data.List.Base.du_foldr_216
                      (coe MAlonzo.Code.Data.Nat.Base.d__'8851'__236) (coe v5) (coe v6))
                   v2)
                (coe v1 v2) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.cat2
d_cat2_1432 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cat2_1432 ~v0 v1 v2 = du_cat2_1432 v1 v2
du_cat2_1432 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cat2_1432 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v2) (coe v4))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backC
d_backC_1442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backC_1442 ~v0 v1 v2 v3 v4 v5 = du_backC_1442 v1 v2 v3 v4 v5
du_backC_1442 ::
  (Integer -> Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backC_1442 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v5 v6
        -> coe du_backC_1442 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v5 v6
        -> coe
             du_backE_1402 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v5 v6 v7 v8 v9
        -> coe
             du_cat2_1432
             (coe
                du_backE_1402 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6)
                (coe v7))
             (coe
                du_backE_1402 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8)
                (coe v9))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backF
d_backF_1504 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backF_1504 ~v0 v1 v2 v3 v4 v5 = du_backF_1504 v1 v2 v3 v4 v5
du_backF_1504 ::
  (Integer -> Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backF_1504 v0 v1 v2 v3 v4
  = case coe v4 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v4)
      (:) v5 v6
        -> coe
             du_cat2_1432
             (coe
                du_backC_1442 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v5)))
             (coe
                du_backF_1504 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backFirst
d_backFirst_1526 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [Integer] -> [Integer]
d_backFirst_1526 ~v0 v1 v2 = du_backFirst_1526 v1 v2
du_backFirst_1526 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [Integer] -> [Integer]
du_backFirst_1526 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                (\ v4 -> coe du_memN_342 v4 v2) v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                   (\ v4 ->
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_342 v4 v2))
                        (coe du_memN_342 v4 v3))
                   v1)
                (coe
                   MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                   (\ v4 ->
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_342 v4 v2))
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_342 v4 v3)))
                   v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backK
d_backK_1540 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_backK_1540 ~v0 v1 v2 = du_backK_1540 v1 v2
du_backK_1540 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_backK_1540 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe du_backK_1540 (coe v0) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v2) (coe v0))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v0))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v3) (coe v0))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v0))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v5) (coe v0))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5) (coe v0))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.loopsB
d_loopsB_1572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_loopsB_1572 ~v0 v1 v2 = du_loopsB_1572 v1 v2
du_loopsB_1572 ::
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_loopsB_1572 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                du_backK_1540 (coe v0)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))
             (coe
                du_loopsB_1572 (coe addInt (coe (1 :: Integer)) (coe v0)) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.shorter
d_shorter_1582 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
d_shorter_1582 ~v0 v1 v2 = du_shorter_1582 v1 v2
du_shorter_1582 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
du_shorter_1582 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                    (coe addInt (coe v3) (coe v4)) (coe addInt (coe v2) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.insertR
d_insertR_1592 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_insertR_1592 ~v0 v1 v2 = du_insertR_1592 v1 v2
du_insertR_1592 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_insertR_1592 v0 v1
  = case coe v1 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_shorter_1582 (coe v0) (coe v2))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe du_insertR_1592 (coe v0) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Round.stay
d_stay_1610 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  Integer -> Integer -> Integer -> [Integer] -> [Integer]
d_stay_1610 ~v0 v1 v2 v3 v4 v5 = du_stay_1610 v1 v2 v3 v4 v5
du_stay_1610 ::
  (Integer -> [Integer]) ->
  Integer -> Integer -> Integer -> [Integer] -> [Integer]
du_stay_1610 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v1) (coe v3))
         (coe
            MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v3) (coe v2)))
      (coe
         MAlonzo.Code.Data.List.Base.du_concatMap_246
         (coe
            (\ v5 ->
               coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v5))
                 (coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v5))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
         (coe
            du_passed_1362 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
            (coe v0 v3) (coe v4)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Compile.Alloc.Round.roundK
d_roundK_1618 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_roundK_1618 ~v0 v1 v2 v3 v4 = du_roundK_1618 v1 v2 v3 v4
du_roundK_1618 ::
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_roundK_1618 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v4 v5
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_useI_366 (coe v4))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe du_defI_368 (coe v4))
                (coe du_roundK_1618 (coe v0) (coe v1) (coe v2) (coe v5)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v4 v5
        -> coe du_stay_1610 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v4 v5 v6 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe du_stay_1610 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6))
                (coe du_stay_1610 (coe v0) (coe v1) (coe v2) (coe v7) (coe v8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v4
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Round.roundB
d_roundB_1640 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
d_roundB_1640 ~v0 v1 v2 v3 v4 v5 = du_roundB_1640 v1 v2 v3 v4 v5
du_roundB_1640 ::
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
du_roundB_1640 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v1) (coe v3))
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v3) (coe v2)))
                (coe
                   du_roundK_1618 (coe v0) (coe v1) (coe v2)
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v5)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                du_roundB_1640 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.loopsFirst
d_loopsFirst_1650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Integer] -> [Integer]
d_loopsFirst_1650 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             du_split_1668 (coe v0) (coe v1) (coe v5) (coe v3)
             (coe
                du_roundB_1640 (coe du_paramsOf_752 (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v4))
                (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4))
                (coe (0 :: Integer)) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc._.split
d_split_1668 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [Integer] -> [Integer] -> [Integer]
d_split_1668 v0 v1 ~v2 v3 v4 v5 = du_split_1668 v0 v1 v3 v4 v5
du_split_1668 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [Integer] -> [Integer] -> [Integer]
du_split_1668 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         MAlonzo.Code.Data.List.Base.du_filter'7495'_674
         (\ v5 -> coe du_memN_342 v5 v4) v3)
      (coe
         d_loopsFirst_1650 (coe v0) (coe v1) (coe v2)
         (coe
            MAlonzo.Code.Data.List.Base.du_filter'7495'_674
            (\ v5 ->
               MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_342 v5 v4))
            v3))
-- Once.LinCore.VCode.Compile.Alloc.loopOrder
d_loopOrder_1676 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] -> [Integer]
d_loopOrder_1676 v0 v1
  = coe
      d_loopsFirst_1650 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1))
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216 (coe du_insertR_1592)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            du_loopsB_1572 (coe (0 :: Integer))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1))))
-- Once.LinCore.VCode.Compile.Alloc.litsC
d_litsC_1680 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_litsC_1680 ~v0 v1 = du_litsC_1680 v1
du_litsC_1680 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_litsC_1680 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> let v4 = coe du_litsC_1680 (coe v3) in
              coe
                (case coe v2 of
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v5 v6 v7
                     -> case coe v3 of
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v8 v9
                            -> case coe v8 of
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v10 v11 v12
                                   -> coe
                                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                        (coe du_memN_342 v6 v11)
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v6)
                                           (coe du_litsC_1680 (coe v9)))
                                        (coe du_litsC_1680 (coe v9))
                                 _ -> coe v4
                          _ -> coe v4
                   _ -> coe v4)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Alloc.litsF
d_litsF_1700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_litsF_1700 ~v0 v1 = du_litsF_1700 v1
du_litsF_1700 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
du_litsF_1700 v0
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_litsC_1680
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)))
      (coe
         MAlonzo.Code.Data.List.Base.du_concatMap_246
         (coe
            (\ v1 ->
               coe
                 du_litsC_1680
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)))
-- Once.LinCore.VCode.Compile.Alloc.copiedC
d_copiedC_1706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_copiedC_1706 ~v0 v1 = du_copiedC_1706 v1
du_copiedC_1706 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_copiedC_1706 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> let v4 = coe du_copiedC_1706 (coe v3) in
              coe
                (case coe v2 of
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v5 v6
                     -> coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v6)
                          (coe du_copiedC_1706 (coe v3))
                   _ -> coe v4)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Alloc.inLoops
d_inLoops_1720 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_inLoops_1720 ~v0 v1 = du_inLoops_1720 v1
du_inLoops_1720 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
du_inLoops_1720 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe
         (\ v1 ->
            coe
              du_roundB_1640
              (coe
                 du_paramsOf_752
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)))
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1))
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))
              (coe (0 :: Integer))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0))))
      (coe
         du_loopsB_1572 (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)))
-- Once.LinCore.VCode.Compile.Alloc.outside
d_outside_1726 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_outside_1726 ~v0 v1 = du_outside_1726 v1
du_outside_1726 :: [Integer] -> [Integer] -> [Integer]
du_outside_1726 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (coe
         (\ v1 ->
            MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_342 v1 v0)))
-- Once.LinCore.VCode.Compile.Alloc.copiedF
d_copiedF_1732 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_copiedF_1732 ~v0 v1 = du_copiedF_1732 v1
du_copiedF_1732 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
du_copiedF_1732 v0
  = coe
      du_outside_1726 (coe du_inLoops_1720 (coe v0))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_copiedC_1706
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v1 ->
                  coe
                    du_copiedC_1706
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0))))
-- Once.LinCore.VCode.Compile.Alloc.lastOf
d_lastOf_1738 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_lastOf_1738 ~v0 v1 v2 = du_lastOf_1738 v1 v2
du_lastOf_1738 :: [Integer] -> [Integer] -> [Integer]
du_lastOf_1738 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         MAlonzo.Code.Data.List.Base.du_filter'7495'_674
         (\ v2 ->
            MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_342 v2 v0))
         v1)
      (coe
         MAlonzo.Code.Data.List.Base.du_filter'7495'_674
         (\ v2 -> coe du_memN_342 v2 v0) v1)
-- Once.LinCore.VCode.Compile.Alloc.allocF
d_allocF_1748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocF_1748 v0 v1 v2 v3
  = coe
      du_allocG_1772 (coe v0) (coe v1) (coe v3)
      (coe
         du_backF_1504
         (coe
            du_defsIn_1380
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v3)))
         (coe
            du_succsOf_1354
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v3)))
         (coe
            du_paramsOf_752
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v3)))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v3)))
      (coe d_graphOf_972 (coe v0) (coe v2) (coe v3))
-- Once.LinCore.VCode.Compile.Alloc._.allocC
d_allocC_1760 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocC_1760 ~v0 ~v1 ~v2 ~v3 v4 = du_allocC_1760 v4
du_allocC_1760 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocC_1760 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         (\ v1 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 (\ v2 -> v2)
              (0 :: Integer) (coe du_colOf_1020 (coe v0) (coe v1))))
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v1 ->
               MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                 (coe
                    addInt (coe (1 :: Integer))
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))))
         (coe (0 :: Integer)) (coe v0))
-- Once.LinCore.VCode.Compile.Alloc._.allocG
d_allocG_1772 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_Graph_892 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocG_1772 v0 v1 ~v2 v3 v4 v5 = du_allocG_1772 v0 v1 v3 v4 v5
du_allocG_1772 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_Graph_892 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocG_1772 v0 v1 v2 v3 v4
  = coe
      du_allocC_1760
      (coe
         du_colourAll_1294 (coe v1) (coe v4) (coe du_wishF_1248 (coe v2))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
            (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3)))
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))
         (coe
            du_lastOf_1738 (coe du_litsF_1700 (coe v2))
            (coe
               du_lastOf_1738 (coe du_copiedF_1732 (coe v2))
               (coe
                  du_backFirst_1526 (coe v3)
                  (coe d_loopOrder_1676 v0 v2 (d_names_902 (coe v4))))))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))

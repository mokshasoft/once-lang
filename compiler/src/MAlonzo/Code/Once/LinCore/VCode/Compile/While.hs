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

module MAlonzo.Code.Once.LinCore.VCode.Compile.While where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Image.Configurations
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.While._.Defs
d_Defs_48 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.While._.LTy
d_LTy_80 a0 a1 = ()
-- Once.LinCore.VCode.Compile.While._.Tm
d_Tm_110 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Compile.While._.Sh
d_Sh_782 a0 a1 = ()
-- Once.LinCore.VCode.Compile.While._.Sh.env
d_env_788 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_env_788 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_env_962 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Sh.ops
d_ops_790 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_ops_790 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_ops_964 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Codeᴵ
d_Code'7477'_804 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Compile.While._.Insᴵ
d_Ins'7477'_806 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Compile.While._.Univ
d_Univ_1172 a0 a1 = ()
-- Once.LinCore.VCode.Compile.While._.In.CIn
d_CIn_1386 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 -> ()
d_CIn_1386 = erased
-- Once.LinCore.VCode.Compile.While._.Univ.cts
d_cts_1614 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_1614 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3144 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.cts⊆
d_cts'8838'_1616 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_1616 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3148 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.keys
d_keys_1618 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_1618 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3134 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.lct
d_lct_1620 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_1620 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3154 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.nus
d_nus_1622 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_1622 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3138 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.obs
d_obs_1624 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_1624 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3140 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.ops
d_ops_1626 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_1626 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3142 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.tys
d_tys_1628 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_1628 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3136 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.tys-cl
d_tys'45'cl_1630 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_1630 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3152 (coe v0)
-- Once.LinCore.VCode.Compile.While.Pre
d_Pre_1632 a0 a1 a2 a3 = ()
data T_Pre_1632
  = C_'91''93'_1636 |
    C__'8759'__1644 MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
                    MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 T_Pre_1632
-- Once.LinCore.VCode.Compile.While.uniqN
d_uniqN_1646 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [Integer] -> Bool
d_uniqN_1646 ~v0 ~v1 v2 = du_uniqN_1646 v2
du_uniqN_1646 :: [Integer] -> Bool
du_uniqN_1646 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Bool.Base.d_not_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v1 v2))
             (coe du_uniqN_1646 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While._▹_
d__'9657'__1658 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  T_Pre_1632 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
d__'9657'__1658 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du__'9657'__1658 v5 v6
du__'9657'__1658 ::
  T_Pre_1632 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
du__'9657'__1658 v0 v1
  = case coe v0 of
      C_'91''93'_1636 -> coe v1
      C__'8759'__1644 v3 v5 v6
        -> coe
             MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1702 v3 v5
             (coe du__'9657'__1658 (coe v6) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.Pops
d_Pops_1668 a0 a1 a2 a3 = ()
data T_Pops_1668 = C_p0_1672 | C_p1_1680 T_Pops_1668
-- Once.LinCore.VCode.Compile.While.popsC
d_popsC_1688 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Pops_1668 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
d_popsC_1688 ~v0 ~v1 v2 ~v3 v4 v5 = du_popsC_1688 v2 v4 v5
du_popsC_1688 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Pops_1668 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
du_popsC_1688 v0 v1 v2
  = case coe v2 of
      C_p0_1672 -> coe MAlonzo.Code.Once.LinCore.Image.Machine.C_end_1694
      C_p1_1680 v6
        -> case coe v0 of
             (:) v7 v8
               -> coe
                    MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1702
                    (coe
                       MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                       (coe v8) (coe v1))
                    (coe MAlonzo.Code.Once.LinCore.Image.Machine.C_epop_1436)
                    (coe du_popsC_1688 (coe v8) (coe v1) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.RoundV
d_RoundV_1696 a0 a1 a2 a3 a4 = ()
data T_RoundV_1696
  = C_rnd_1716 [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
               MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
               MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
               [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] T_Pre_1632
               MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
               MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 |
    C_rno_1720
-- Once.LinCore.VCode.Compile.While.consR
d_consR_1732 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_RoundV_1696 -> T_RoundV_1696
d_consR_1732 ~v0 ~v1 ~v2 v3 ~v4 v5 ~v6 v7 = du_consR_1732 v3 v5 v7
du_consR_1732 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  T_RoundV_1696 -> T_RoundV_1696
du_consR_1732 v0 v1 v2
  = case coe v2 of
      C_rnd_1716 v3 v4 v5 v6 v7 v8 v9
        -> coe
             C_rnd_1716 (coe v3) (coe v4) (coe v5) (coe v6)
             (coe C__'8759'__1644 v0 v1 v7) (coe v8) (coe v9)
      C_rno_1720 -> coe C_rno_1720
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.roundV
d_roundV_1750 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_RoundV_1696
d_roundV_1750 ~v0 ~v1 v2 ~v3 v4 = du_roundV_1750 v2 v4
du_roundV_1750 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_RoundV_1696
du_roundV_1750 v0 v1
  = let v2 = coe C_rno_1720 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1702 v4 v6 v7
           -> coe
                du_consR_1732 (coe v4) (coe v6)
                (coe du_roundV_1750 (coe v4) (coe v7))
         MAlonzo.Code.Once.LinCore.Image.Machine.C_case_1714 v8 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v10 v11
                  -> case coe v11 of
                       (:) v12 v13
                         -> case coe v12 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v14 v15
                                -> coe
                                     C_rnd_1716 (coe v10) (coe v14) (coe v15) (coe v13)
                                     (coe C_'91''93'_1636) (coe v8) (coe v9)
                              _ -> coe v2
                       _ -> coe v2
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.While.PopsV
d_PopsV_1768 a0 a1 a2 a3 a4 a5 = ()
data T_PopsV_1768 = C_pv_1778 T_Pops_1668 | C_pvn_1784
-- Once.LinCore.VCode.Compile.While.consP
d_consP_1796 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_PopsV_1768 -> T_PopsV_1768
d_consP_1796 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_consP_1796 v7
du_consP_1796 :: T_PopsV_1768 -> T_PopsV_1768
du_consP_1796 v0
  = case coe v0 of
      C_pv_1778 v2 -> coe C_pv_1778 (coe C_p1_1680 v2)
      C_pvn_1784 -> coe C_pvn_1784
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.popsV
d_popsV_1808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_PopsV_1768
d_popsV_1808 ~v0 ~v1 v2 ~v3 ~v4 v5 = du_popsV_1808 v2 v5
du_popsV_1808 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_PopsV_1768
du_popsV_1808 v0 v1
  = let v2 = coe C_pvn_1784 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_end_1694
           -> coe C_pv_1778 (coe C_p0_1672)
         MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1702 v4 v6 v7
           -> case coe v6 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_epop_1436
                  -> case coe v0 of
                       (:) v11 v12
                         -> coe du_consP_1796 (coe du_popsV_1808 (coe v12) (coe v7))
                       _ -> coe v2
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.While.FinS
d_FinS_1818 a0 a1 a2 a3 a4 = ()
data T_FinS_1818
  = C_fin'45'l_1832 | C_fin'45'r_1846 | C_fin'45'o_1854
-- Once.LinCore.VCode.Compile.While.finS
d_finS_1862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  T_FinS_1818
d_finS_1862 ~v0 ~v1 v2 v3 v4 = du_finS_1862 v2 v3 v4
du_finS_1862 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  T_FinS_1818
du_finS_1862 v0 v1 v2
  = let v3 = coe C_fin'45'o_1854 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_prim_1320 v4 v5 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v11 v12
                  -> case coe v12 of
                       (:) v13 v14
                         -> case coe v1 of
                              MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v15 v16
                                -> case coe v16 of
                                     (:) v17 v18
                                       -> case coe v10 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
                                              -> case coe v17 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v22 v23
                                                     -> coe C_fin'45'l_1832
                                                   _ -> coe v3
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
                                              -> case coe v17 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v22 v23
                                                     -> coe C_fin'45'r_1846
                                                   _ -> coe v3
                                            _ -> coe v3
                                     _ -> coe v3
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v3)
-- Once.LinCore.VCode.Compile.While.popsOK
d_popsOK_1878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_PopsV_1768 -> Bool
d_popsOK_1878 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_popsOK_1878 v6
du_popsOK_1878 :: T_PopsV_1768 -> Bool
du_popsOK_1878 v0
  = case coe v0 of
      C_pv_1778 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_pvn_1784 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.ArmV
d_ArmV_1884 a0 a1 a2 a3 a4 = ()
data T_ArmV_1884
  = C_aout_1906 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
                MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
                [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] T_Pre_1632
                T_Pops_1668 |
    C_around_1926 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
                  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
                  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] T_Pre_1632
                  T_Pops_1668 |
    C_ano_1932
-- Once.LinCore.VCode.Compile.While.consA
d_consA_1944 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_ArmV_1884 -> T_ArmV_1884
d_consA_1944 ~v0 ~v1 ~v2 v3 ~v4 v5 ~v6 v7 = du_consA_1944 v3 v5 v7
du_consA_1944 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  T_ArmV_1884 -> T_ArmV_1884
du_consA_1944 v0 v1 v2
  = case coe v2 of
      C_aout_1906 v3 v4 v5 v10 v11
        -> coe C_aout_1906 v3 v4 v5 (coe C__'8759'__1644 v0 v1 v10) v11
      C_around_1926 v3 v4 v5 v10 v11
        -> coe C_around_1926 v3 v4 v5 (coe C__'8759'__1644 v0 v1 v10) v11
      C_ano_1932 -> coe C_ano_1932
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.armV
d_armV_1966 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_ArmV_1884
d_armV_1966 v0 v1 v2 v3 v4
  = let v5 = coe C_ano_1932 in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1702 v7 v9 v10
           -> coe
                d_armI_1978 (coe v0) (coe v1) (coe v2) (coe v7) (coe v3) (coe v9)
                (coe v10)
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.While.armI
d_armI_1978 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_ArmV_1884
d_armI_1978 v0 v1 v2 v3 v4 v5 v6
  = coe
      d_armF_1990 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe du_finS_1862 (coe v2) (coe v3) (coe v5))
-- Once.LinCore.VCode.Compile.While.armF
d_armF_1990 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_FinS_1818 -> T_ArmV_1884
d_armF_1990 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_fin'45'l_1832
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
               -> case coe v15 of
                    (:) v16 v17
                      -> case coe v3 of
                           MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v18 v19
                             -> case coe v19 of
                                  (:) v20 v21
                                    -> case coe v20 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v22 v23
                                           -> case coe v5 of
                                                MAlonzo.Code.Once.LinCore.Image.Machine.C_prim_1320 v24 v25 v30
                                                  -> coe
                                                       du_outP_2008 (coe v24) (coe v25) (coe v14)
                                                       (coe v16) (coe v23) (coe v17)
                                                       (coe du_popsV_1808 (coe v14) (coe v6))
                                                       (coe
                                                          d_armV_1966 (coe v0) (coe v1)
                                                          (coe
                                                             MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                                                             (coe v14)
                                                             (coe
                                                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                   (coe v16) (coe v23))
                                                                (coe v17)))
                                                          (coe v4) (coe v6))
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fin'45'r_1846
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
               -> case coe v15 of
                    (:) v16 v17
                      -> case coe v3 of
                           MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v18 v19
                             -> case coe v19 of
                                  (:) v20 v21
                                    -> case coe v20 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v22 v23
                                           -> case coe v5 of
                                                MAlonzo.Code.Once.LinCore.Image.Machine.C_prim_1320 v24 v25 v30
                                                  -> coe
                                                       du_roundP_2026 (coe v24) (coe v25) (coe v14)
                                                       (coe v22) (coe v16) (coe v17)
                                                       (coe du_popsV_1808 (coe v14) (coe v6))
                                                       (coe
                                                          d_armV_1966 (coe v0) (coe v1)
                                                          (coe
                                                             MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                                                             (coe v14)
                                                             (coe
                                                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                   (coe v22) (coe v16))
                                                                (coe v17)))
                                                          (coe v4) (coe v6))
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fin'45'o_1854
        -> coe
             du_consA_1944 (coe v3) (coe v5)
             (coe d_armV_1966 (coe v0) (coe v1) (coe v3) (coe v4) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.outP
d_outP_2008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_PopsV_1768 -> T_ArmV_1884 -> T_ArmV_1884
d_outP_2008 ~v0 ~v1 v2 v3 v4 v5 v6 v7 ~v8 ~v9 v10 v11
  = du_outP_2008 v2 v3 v4 v5 v6 v7 v10 v11
du_outP_2008 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_PopsV_1768 -> T_ArmV_1884 -> T_ArmV_1884
du_outP_2008 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      C_pv_1778 v9 -> coe C_aout_1906 v0 v1 v2 (coe C_'91''93'_1636) v9
      C_pvn_1784
        -> coe
             du_consA_1944
             (coe
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                (coe v2)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v3)
                      (coe v4))
                   (coe v5)))
             (coe
                MAlonzo.Code.Once.LinCore.Image.Machine.C_prim_1320 v0 v1
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940))
             (coe v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.roundP
d_roundP_2026 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_PopsV_1768 -> T_ArmV_1884 -> T_ArmV_1884
d_roundP_2026 ~v0 ~v1 v2 v3 v4 v5 v6 v7 ~v8 ~v9 v10 v11
  = du_roundP_2026 v2 v3 v4 v5 v6 v7 v10 v11
du_roundP_2026 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_PopsV_1768 -> T_ArmV_1884 -> T_ArmV_1884
du_roundP_2026 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      C_pv_1778 v9 -> coe C_around_1926 v0 v1 v2 (coe C_'91''93'_1636) v9
      C_pvn_1784
        -> coe
             du_consA_1944
             (coe
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                (coe v2)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v3)
                      (coe v4))
                   (coe v5)))
             (coe
                MAlonzo.Code.Once.LinCore.Image.Machine.C_prim_1320 v0 v1
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948))
             (coe v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.armOK
d_armOK_2064 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_ArmV_1884 -> Bool
d_armOK_2064 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_armOK_2064 v5
du_armOK_2064 :: T_ArmV_1884 -> Bool
du_armOK_2064 v0
  = case coe v0 of
      C_aout_1906 v1 v2 v3 v8 v9
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_around_1926 v1 v2 v3 v8 v9
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_ano_1932 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.roundOK
d_roundOK_2072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_RoundV_1696 -> Bool
d_roundOK_2072 v0 v1 ~v2 v3 ~v4 v5 = du_roundOK_2072 v0 v1 v3 v5
du_roundOK_2072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  T_RoundV_1696 -> Bool
du_roundOK_2072 v0 v1 v2 v3
  = case coe v3 of
      C_rnd_1716 v4 v5 v6 v7 v8 v9 v10
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_armOK_2064
                (coe
                   d_armV_1966 (coe v0) (coe v1)
                   (coe
                      MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                      (coe v4)
                      (coe
                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5) (coe v7)))
                   (coe v2) (coe v9)))
             (coe
                du_armOK_2064
                (coe
                   d_armV_1966 (coe v0) (coe v1)
                   (coe
                      MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                      (coe v4)
                      (coe
                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v6) (coe v7)))
                   (coe v2) (coe v10)))
      C_rno_1720 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.Cov._.CIn
d_CIn_2102 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 -> ()
d_CIn_2102 = erased
-- Once.LinCore.VCode.Compile.While.Cov.cinPre
d_cinPre_2262 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  T_Pre_1632 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cinPre_2262 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8
  = du_cinPre_2262 v6 v8
du_cinPre_2262 ::
  T_Pre_1632 -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cinPre_2262 v0 v1
  = case coe v0 of
      C_'91''93'_1636
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v1)
      C__'8759'__1644 v3 v5 v6
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe du_cinPre_2262 (coe v6) (coe v8))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe du_cinPre_2262 (coe v6) (coe v8)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.Cov.cinPops
d_cinPops_2284 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Pops_1668 -> AgdaAny
d_cinPops_2284 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 = du_cinPops_2284 v3 v6
du_cinPops_2284 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Pops_1668 -> AgdaAny
du_cinPops_2284 v0 v1
  = case coe v1 of
      C_p0_1672 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_p1_1680 v5
        -> case coe v0 of
             (:) v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe du_cinPops_2284 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.Cov.cinArm
d_cinArm_2302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  T_Pre_1632 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  AgdaAny -> AgdaAny -> AgdaAny
d_cinArm_2302 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 v10 v11
  = du_cinArm_2302 v7 v10 v11
du_cinArm_2302 :: T_Pre_1632 -> AgdaAny -> AgdaAny -> AgdaAny
du_cinArm_2302 v0 v1 v2
  = case coe v0 of
      C_'91''93'_1636 -> coe v2
      C__'8759'__1644 v4 v6 v7
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v8)
                    (coe du_cinArm_2302 (coe v7) (coe v9) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
